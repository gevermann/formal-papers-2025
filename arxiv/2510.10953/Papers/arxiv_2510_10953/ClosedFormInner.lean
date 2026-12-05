module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.ClosedFormCases

/-!
# Closed-Form Inner Mode Worst-Case Cost on `[0, ∞)` (`arXiv:2510.10953`)

Case 2c optimality ($t \ge b_4$), full five-piece Theorem 3 characterization of $\Pi_l(t_g)$ on
$[0, \infty)$, unconditional infimal strong duality on $[0, \infty)$, dual attainment away from
the single degenerate boundary corner $(s, t) = (s_{\min}, m + m(1+s)/(1-s))$, boundary
non-attainment witness, and convexity of `closedFormInnerCost` on $[0, \infty)$ for Zhu, Yu, and
Huang (`arXiv:2510.10953`).

## Main declarations

- **Case 2c & global closed form**: `innerModeCost_Ici_eq_innerPiece5`,
  `innerModeCost_eq_closedForm_Ici`, `convexOn_closedFormInnerCost_Ici`.
- **Strong duality & boundary behavior**: `exists_piDual_eq_innerModeCost_Ici_of_not_boundary`,
  `innerModeCost_eq_sInf_piDualObj_Ici`, `piDual_not_attained_Ici_boundary_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{thm:thm1}`, lines 524–554): `innerModeCost_eq_closedForm_Ici`,
  `convexOn_closedFormInnerCost_Ici`.
- Appendix A.3 (`\label{proof: thm1}`, Case 2c, lines 3490–3919 and 4030–4063):
  `innerModeCost_Ici_eq_innerPiece5`, `innerModeCost_eq_sInf_piDualObj_Ici`,
  `exists_piDual_eq_innerModeCost_Ici_of_not_boundary`,
  `piDual_not_attained_Ici_boundary_witness`.

## Formalization notes

In Appendix A.3 (Case 2c), when $s = (\sigma^2 - m^2)/(\sigma^2 + m^2)$ and
$t = m + m(1 + s)/(1 - s)$ with $b + q > 0$, the auxiliary parameter $d$ vanishes, so primal
attainment holds via `twoPointModeMeasure m σ s` and infimal strong duality still holds on
$[0, \infty)$ (`innerModeCost_eq_sInf_piDualObj_Ici`), whereas finite dual attainment fails
(`piDual_not_attained_Ici_boundary_witness`).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Case 2c Optimality and Full Closed-Form Theorem -/

section Case5AndClosedForm

private lemma innerPiece5_eq_of_d {m σ s b q t : ℝ} (hm : 0 < m) (hβ : 0 < betaVal m σ s)
    (ht : m < t) :
    innerPiece5 m σ s b q t =
      b * t + q * m - (b + q) / 2 *
        (m + betaVal m σ s * t -
          betaVal m σ s * Real.sqrt (case5Disc m σ s t / betaVal m σ s)) := by
  have hu : 0 < t - m := sub_pos.mpr ht
  rw [innerPiece5_def]
  have hrad : betaVal m σ s *
      (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)) =
      (betaVal m σ s / (t - m)) ^ 2 * (case5Disc m σ s t / betaVal m σ s) := by
    rw [case5Disc_def]; field_simp [hm.ne', hβ.ne', hu.ne']; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show (t - m) * (betaVal m σ s / (t - m) * Real.sqrt (case5Disc m σ s t / betaVal m σ s)) =
      betaVal m σ s * Real.sqrt (case5Disc m σ s t / betaVal m σ s) by field_simp [hu.ne']]

private lemma case5_primal_aux {m σ s b q t β w1 w2 d : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hw1 : 0 < w1) (hw2 : 0 < w2) (hd : 0 < d)
    (hw_sum : w1 + w2 = σ ^ 2) (hw_diff : w1 - w2 = s * σ ^ 2)
    (hβ_w2 : β + w2 / m ^ 2 = 1) (hmom : w2 * (w1 + w2) ≤ m ^ 2 * w1)
    (hw1_le_2u : m * w1 ≤ 2 * (t - m) * w2)
    (hd_sq : β * d ^ 2 = β * (t - m) ^ 2 + w1 - 2 * (t - m) * w2 / m)
    (hp5 : innerPiece5 m σ s b q t = b * t + q * m - (b + q) / 2 * (m + β * t - β * d)) :
    ∃ μ ∈ modeAmbiguitySet (Set.Ici 0) m σ s,
      ∫ ξ, newsvendorCost b q t ξ ∂μ = innerPiece5 m σ s b q t := by
  have hmt : m < t := by
    by_contra hle; push Not at hle
    have : 2 * (t - m) * w2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hw2.le
    nlinarith [mul_pos hm hw1]
  have hd_le_u : d ≤ t - m := by
    have hdiv : w1 ≤ 2 * (t - m) * w2 / m := (le_div_iff₀ hm).mpr (by linarith)
    have hsq : β * d ^ 2 ≤ β * (t - m) ^ 2 := by rw [hd_sq]; linarith
    have hd2_le : d ^ 2 ≤ (t - m) ^ 2 := le_of_mul_le_mul_left hsq hβ
    nlinarith
  have hdiff_sq : (w2 / m - β * (t - m)) ^ 2 ≤ (β * d) ^ 2 := by
    have hnonneg : 0 ≤ (m ^ 2 * w1 - w2 * (w1 + w2)) / m ^ 2 :=
      div_nonneg (sub_nonneg.mpr hmom) (sq_nonneg m)
    have hid : β * (β * (t - m) ^ 2 + w1 - 2 * (t - m) * w2 / m) =
        (w2 / m - β * (t - m)) ^ 2 + (m ^ 2 * w1 - w2 * (w1 + w2)) / m ^ 2 := by
      have : β = 1 - w2 / m ^ 2 := by linarith
      rw [this]; field_simp [hm.ne']; ring
    nlinarith [hd_sq]
  have habs_le : |w2 / m - β * (t - m)| ≤ β * d := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact hdiff_sq
  have hp₁ : 0 ≤ w2 / m ^ 2 := by positivity
  have hp₂ : 0 ≤ (β - (w2 / m - β * (t - m)) / d) / 2 := by
    have hdiv : (w2 / m - β * (t - m)) / d ≤ β := (div_le_iff₀ hd).mpr (abs_le.mp habs_le).2
    linarith
  have hp₃ : 0 ≤ (β + (w2 / m - β * (t - m)) / d) / 2 := by
    have hdiv : -β ≤ (w2 / m - β * (t - m)) / d :=
      (le_div_iff₀ hd).mpr (by linarith [(abs_le.mp habs_le).1])
    linarith
  refine ⟨threePointDirac (w2 / m ^ 2) ((β - (w2 / m - β * (t - m)) / d) / 2)
      ((β + (w2 / m - β * (t - m)) / d) / 2) 0 (t - d) (t + d),
    threePointDirac_mem_modeAmbiguitySet_Ici hp₁ hp₂ hp₃ (by linarith) le_rfl (by linarith)
      (by linarith) ?_ ?_ ?_, ?_⟩
  · have hβm : β * m + w2 / m = m := by
      calc β * m + w2 / m = m * (β + w2 / m ^ 2) := by field_simp [hm.ne']
        _ = m := by rw [hβ_w2, mul_one]
    calc w2 / m ^ 2 * 0 + (β - (w2 / m - β * (t - m)) / d) / 2 * (t - d) +
          (β + (w2 / m - β * (t - m)) / d) / 2 * (t + d)
        = β * t + w2 / m - β * (t - m) := by field_simp [hd.ne']; ring
      _ = m := by linarith
  · calc w2 / m ^ 2 * (0 - m) ^ 2 +
          (β - (w2 / m - β * (t - m)) / d) / 2 * (t - d - m) ^ 2 +
          (β + (w2 / m - β * (t - m)) / d) / 2 * (t + d - m) ^ 2
        = w2 + (β * (t - m) ^ 2 + β * d ^ 2 + 2 * (t - m) * w2 / m - 2 * β * (t - m) ^ 2) := by
          field_simp [hm.ne', hd.ne']; ring
      _ = w1 + w2 := by rw [hd_sq]; ring
      _ = σ ^ 2 := hw_sum
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    calc w2 / m ^ 2 * 0 ^ 2 +
          (β - (w2 / m - β * (t - m)) / d) / 2 * (t - d - m) ^ 2 +
          (β + (w2 / m - β * (t - m)) / d) / 2 * (t + d - m) ^ 2 -
          (w2 / m ^ 2 * (m - 0) ^ 2 +
            (β - (w2 / m - β * (t - m)) / d) / 2 * 0 ^ 2 +
            (β + (w2 / m - β * (t - m)) / d) / 2 * 0 ^ 2)
        = (β * (t - m) ^ 2 + β * d ^ 2 + 2 * (t - m) * w2 / m - 2 * β * (t - m) ^ 2) - w2 := by
          field_simp [hm.ne', hd.ne']; ring
      _ = w1 - w2 := by rw [hd_sq]; ring
      _ = s * σ ^ 2 := hw_diff
  · rw [integral_threePointDirac hp₁ hp₂ hp₃, newsvendorCost_of_ge (by linarith),
      newsvendorCost_of_ge (by linarith), newsvendorCost_of_le (by linarith), hp5]
    have hβ_sub : β = 1 - w2 / m ^ 2 := by linarith
    rw [hβ_sub]; field_simp [hm.ne', hd.ne']; ring

private lemma case5_dual_aux {m σ s b q t β w1 w2 d : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hm : 0 < m) (hβ : 0 < β) (hw1 : 0 < w1) (hw2 : 0 < w2) (hd : 0 < d)
    (hw1_eq : w1Val σ s = w1) (hw2_eq : w2Val σ s = w2)
    (hβ_w2 : β + w2 / m ^ 2 = 1) (hw1_le_2u : m * w1 ≤ 2 * (t - m) * w2)
    (hd_sq : β * d ^ 2 = β * (t - m) ^ 2 + w1 - 2 * (t - m) * w2 / m)
    (hp5 : innerPiece5 m σ s b q t = b * t + q * m - (b + q) / 2 * (m + β * t - β * d)) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece5 m σ s b q t := by
  have hmt : m < t := by
    by_contra hle; push Not at hle
    have : 2 * (t - m) * w2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hw2.le
    nlinarith [mul_pos hm hw1]
  have hd_le_u : d ≤ t - m := by
    have hdiv : w1 ≤ 2 * (t - m) * w2 / m := (le_div_iff₀ hm).mpr (by linarith)
    have hsq : β * d ^ 2 ≤ β * (t - m) ^ 2 := by rw [hd_sq]; linarith
    have hd2_le : d ^ 2 ≤ (t - m) ^ 2 := le_of_mul_le_mul_left hsq hβ
    have htm_nn : 0 ≤ t - m := by linarith
    nlinarith
  let y₁ := (b + q) / (4 * d)
  let α := (q - b) / 2 - (b + q) * (t - m) / (2 * d)
  let β_d := q * d - α * (t - m + d) - y₁ * (t - m + d) ^ 2
  let y₂ := (b * t - β_d + α * m) / m ^ 2
  have hy₂ : y₂ ≤ 0 := by
    have hprod : y₂ * m ^ 2 ≤ 0 := by
      have hid : y₂ * m ^ 2 =
          -(b + q) / (4 * d) * ((t - m - d) * (2 * m + (t - m) - d)) := by
        dsimp only [y₂, β_d, α, y₁]; field_simp [hm.ne', hd.ne']; ring
      rw [hid]
      have h1 : -(b + q) / (4 * d) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ (t - m - d) * (2 * m + (t - m) - d) :=
        mul_nonneg (sub_nonneg.mpr hd_le_u) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    exact nonpos_of_mul_nonpos_left hprod (sq_pos_of_pos hm)
  have hβ_m : β_d - b * (t - m) = (b + q) / (4 * d) * (t - m - d) ^ 2 := by
    dsimp only [β_d, α, y₁]; field_simp [hd.ne']; ring
  refine ⟨β_d, α, y₁, y₂, ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ _ ↦ ?_, fun ξ hξ0 hmξ ↦ ?_⟩
    · rw [newsvendorCost_eq_max (add_nonneg hb hq)]
      refine max_le ?_ ?_
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - q * (ξ - t) =
            (b + q) / (4 * d) * (ξ - (t + d)) ^ 2 := by
          dsimp only [β_d, α, y₁]; field_simp [hd.ne']; ring
        have hnn : 0 ≤ (b + q) / (4 * d) * (ξ - (t + d)) ^ 2 := by positivity
        linarith
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - b * (t - ξ) =
            (b + q) / (4 * d) * (ξ - (t - d)) ^ 2 := by
          dsimp only [β_d, α, y₁]; field_simp [hd.ne']; ring
        have hnn : 0 ≤ (b + q) / (4 * d) * (ξ - (t - d)) ^ 2 := by positivity
        linarith
    · rw [newsvendorCost_of_ge (by linarith)]
      have hid : β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - b * (t - ξ) =
          (ξ / m) * (β_d - b * (t - m)) + (-y₂) * ξ * (m - ξ) := by
        dsimp only [y₂]; field_simp [hm.ne']; ring
      have hterm1 : 0 ≤ (ξ / m) * (β_d - b * (t - m)) := by
        rw [hβ_m]; have : 0 ≤ ξ := hξ0; positivity
      have hterm2 : 0 ≤ (-y₂) * ξ * (m - ξ) := by
        have : 0 ≤ -y₂ := neg_nonneg.mpr hy₂
        have : 0 ≤ ξ := hξ0
        have : 0 ≤ m - ξ := sub_nonneg.mpr hmξ.le
        positivity
      linarith
  · rw [splitPiDualObj_def, hp5, hw1_eq, hw2_eq]
    have hβ_sub : β = 1 - w2 / m ^ 2 := by linarith
    have hw1_rel : w1 = β * d ^ 2 - β * (t - m) ^ 2 + 2 * (t - m) * w2 / m := by linarith
    rw [hw1_rel]; dsimp only [y₂, β_d, α, y₁]; rw [hβ_sub]
    field_simp [hm.ne', hd.ne']; ring

private lemma case5_d_zero_dual_aux {m σ s b q t u ε : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hm : 0 < m) (hu : 0 < u) (hε : 0 < ε) (hu_eq : u = t - m)
    (hε_ub : (b + q) * ε ≤ (b + q) ^ 2 * u / 8)
    (hw1_u2 : w1Val σ s = betaVal m σ s * u ^ 2)
    (hw2_u : w2Val σ s / m = betaVal m σ s * u)
    (hm_t : (w2Val σ s / m ^ 2) * t = u)
    (hp5_val : innerPiece5 m σ s b q t = b * u) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece5 m σ s b q t + betaVal m σ s * ε := by
  let y₁ := (b + q) ^ 2 / (16 * ε)
  let α := (q - b) / 2 - 2 * y₁ * u
  let β_d := ε - (q - b) * u / 2 + y₁ * u ^ 2
  let y₂ := (b * t - β_d + α * m) / m ^ 2
  have hy₂ : y₂ ≤ 0 := by
    have hprod : y₂ * m ^ 2 ≤ 0 := by
      have hid : y₂ * m ^ 2 = (b + q) * (m + u) / 2 - ε - y₁ * u * (2 * m + u) := by
        dsimp only [y₂, β_d, α]; rw [hu_eq]; field_simp [hm.ne']; ring
      rw [hid]
      rcases eq_or_lt_of_le (add_nonneg hb hq) with hbq0 | hbq_pos
      · have hbq : b + q = 0 := hbq0.symm
        dsimp only [y₁]; rw [hbq]; norm_num; linarith
      · have hy1_u : (b + q) / 2 ≤ y₁ * u := by
          have h1 : (b + q) / 2 ≤ (b + q) ^ 2 * u / (16 * ε) := by
            rw [le_div_iff₀ (by positivity)]
            have h8 := mul_le_mul_of_nonneg_left hε_ub (by norm_num : (0 : ℝ) ≤ 8)
            have : (8 : ℝ) * ((b + q) * ε) = (b + q) / 2 * (16 * ε) := by ring
            have : (8 : ℝ) * ((b + q) ^ 2 * u / 8) = (b + q) ^ 2 * u := by ring
            linarith
          have h2 : (b + q) ^ 2 * u / (16 * ε) = y₁ * u := by dsimp only [y₁]; ring
          linarith
        have hstep1 : (b + q) / 2 * (2 * m + u) ≤ y₁ * u * (2 * m + u) :=
          mul_le_mul_of_nonneg_right hy1_u (by positivity)
        have hpos_m : 0 < (b + q) * m / 2 := by positivity
        linarith
    exact nonpos_of_mul_nonpos_left hprod (sq_pos_of_pos hm)
  have hβ_m : 0 ≤ β_d - b * u := by
    have hid : β_d - b * u = (4 * ε - (b + q) * u) ^ 2 / (16 * ε) := by
      dsimp only [β_d, y₁]; field_simp [hε.ne']; ring
    have hden : 0 < 16 * ε := by positivity
    rw [hid]; exact div_nonneg (sq_nonneg _) hden.le
  refine ⟨β_d, α, y₁, y₂, ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ _ ↦ ?_, fun ξ hξ0 hmξ ↦ ?_⟩
    · rw [newsvendorCost_eq_max (add_nonneg hb hq)]
      refine max_le ?_ ?_
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - q * (ξ - t) =
            (4 * ε - (b + q) * (ξ - t)) ^ 2 / (16 * ε) := by
          dsimp only [β_d, α, y₁]; rw [hu_eq]; field_simp [hε.ne']; ring
        have hnn : 0 ≤ (4 * ε - (b + q) * (ξ - t)) ^ 2 / (16 * ε) := by positivity
        linarith
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - b * (t - ξ) =
            (4 * ε + (b + q) * (ξ - t)) ^ 2 / (16 * ε) := by
          dsimp only [β_d, α, y₁]; rw [hu_eq]; field_simp [hε.ne']; ring
        have hnn : 0 ≤ (4 * ε + (b + q) * (ξ - t)) ^ 2 / (16 * ε) := by positivity
        linarith
    · rw [newsvendorCost_of_ge (by linarith)]
      have hid : β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - b * (t - ξ) =
          (ξ / m) * (β_d - b * u) + (-y₂) * ξ * (m - ξ) := by
        dsimp only [y₂]; rw [hu_eq]; field_simp [hm.ne']; ring
      have hterm1 : 0 ≤ (ξ / m) * (β_d - b * u) := by
        have : 0 ≤ ξ := hξ0; positivity
      have hterm2 : 0 ≤ (-y₂) * ξ * (m - ξ) := by
        have : 0 ≤ -y₂ := neg_nonneg.mpr hy₂
        have : 0 ≤ ξ := hξ0
        have : 0 ≤ m - ξ := sub_nonneg.mpr hmξ.le
        positivity
      linarith
  · rw [splitPiDualObj_def, hp5_val]
    have hrew : β_d + w1Val σ s * y₁ + w2Val σ s * y₂ =
        (w2Val σ s / m ^ 2) * b * t +
          (betaVal m σ s * β_d + w1Val σ s * y₁ + (w2Val σ s / m) * α) := by
      dsimp only [y₂]; rw [betaVal_eq_one_sub_w2Val_div]; field_simp [hm.ne']; ring
    have hβ_cancel : betaVal m σ s * β_d + betaVal m σ s * u ^ 2 * y₁ + betaVal m σ s * u * α =
        betaVal m σ s * ε := by
      dsimp only [β_d, α]; ring
    rw [hrew, hw1_u2, hw2_u, hβ_cancel,
      show (w2Val σ s / m ^ 2) * b * t = b * ((w2Val σ s / m ^ 2) * t) by ring, hm_t]

private lemma case5_primal_of_d_zero {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hdisc : case5Disc m σ s t = 0) :
    ∫ ξ, newsvendorCost b q t ξ ∂(twoPointModeMeasure m σ s) = innerPiece5 m σ s b q t := by
  have hβ := betaVal_pos h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨hs_eq, ht_eq⟩ := (case5Disc_eq_zero_iff h t).mp hdisc
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hden : σ ^ 2 + m ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hm)).ne'
  have hsub : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
    linarith [(div_eq_iff hden).mp hs_eq.symm]
  have hu : 0 < t - m := by rw [ht_eq, add_sub_cancel_left]; positivity
  have hβt_eq_m : betaVal m σ s * t = m := by
    rw [betaVal_def, hsub, ht_eq]; field_simp [hm.ne', h1m.ne']; ring
  have hp5_val : innerPiece5 m σ s b q t = b * (t - m) := by
    rw [innerPiece5_eq_of_d hm hβ (by linarith), hdisc, zero_div, Real.sqrt_zero,
      mul_zero, sub_zero, hβt_eq_m]; ring
  let r₁ := Real.sqrt (1 - s); let r₂ := Real.sqrt (1 + s)
  have hr₁ : 0 < r₁ := Real.sqrt_pos_of_pos h1m
  have hr₂ : 0 < r₂ := Real.sqrt_pos_of_pos h1p
  have hr₁_sq : r₁ ^ 2 = 1 - s := Real.sq_sqrt h1m.le
  have hr₂_sq : r₂ ^ 2 = 1 + s := Real.sq_sqrt h1p.le
  have hpt1 : m - σ * r₁ / r₂ = 0 := by
    rw [sub_eq_zero, eq_div_iff hr₂.ne']
    have hsq : (m * r₂) ^ 2 = (σ * r₁) ^ 2 := by
      rw [mul_pow, mul_pow, hr₂_sq, hr₁_sq]; linarith
    have hnn1 : 0 ≤ m * r₂ := by positivity
    have hnn2 : 0 ≤ σ * r₁ := by positivity
    nlinarith
  have hpt2 : m + σ * r₂ / r₁ = t := by
    rw [ht_eq, add_right_inj, div_eq_div_iff hr₁.ne' h1m.ne']
    have hsq : (σ * r₂ * (1 - s)) ^ 2 = (m * (1 + s) * r₁) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hr₂_sq, hr₁_sq]
      calc σ ^ 2 * (1 + s) * (1 - s) ^ 2 = ((1 - s) * σ ^ 2) * (1 + s) * (1 - s) := by ring
        _ = ((1 + s) * m ^ 2) * (1 + s) * (1 - s) := by rw [hsub]
        _ = m ^ 2 * (1 + s) ^ 2 * (1 - s) := by ring
    have hnn1 : 0 ≤ σ * r₂ * (1 - s) := by positivity
    have hnn2 : 0 ≤ m * (1 + s) * r₁ := by positivity
    nlinarith
  rw [integral_twoPointModeMeasure_newsvendorCost hs1 hs2]
  change ((1 + s) / 2) * newsvendorCost b q t (m - σ * r₁ / r₂) +
    ((1 - s) / 2) * newsvendorCost b q t (m + σ * r₂ / r₁) = innerPiece5 m σ s b q t
  rw [hpt1, hpt2, newsvendorCost_of_ge (by linarith), newsvendorCost_self, mul_zero, add_zero,
    hp5_val, ht_eq]
  field_simp [h1m.ne']; ring

private lemma case5_dual_eps_of_d_zero {m σ s b q t ε : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hdisc : case5Disc m σ s t = 0) (hε : 0 < ε)
    (hε_ub : (b + q) * ε ≤ (b + q) ^ 2 * (t - m) / 8) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece5 m σ s b q t + betaVal m σ s * ε := by
  have hβ := betaVal_pos h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨hs_eq, ht_eq⟩ := (case5Disc_eq_zero_iff h t).mp hdisc
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hden : σ ^ 2 + m ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hm)).ne'
  have hsub : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
    linarith [(div_eq_iff hden).mp hs_eq.symm]
  have hu_eq : t - m = m * (1 + s) / (1 - s) := by rw [ht_eq]; ring
  have hu : 0 < t - m := by rw [hu_eq]; positivity
  have hβ_eq_half : betaVal m σ s = (1 - s) / 2 := by
    rw [betaVal_def, hsub]; field_simp [hm.ne']; ring
  have hβt_eq_m : betaVal m σ s * t = m := by
    rw [hβ_eq_half, ht_eq]; field_simp [h1m.ne']; ring
  have hp5_val : innerPiece5 m σ s b q t = b * (t - m) := by
    rw [innerPiece5_eq_of_d hm hβ (by linarith), hdisc, zero_div, Real.sqrt_zero,
      mul_zero, sub_zero, hβt_eq_m]; ring
  have hw1_u2 : w1Val σ s = betaVal m σ s * (t - m) ^ 2 := by
    calc w1Val σ s = (1 + s) * σ ^ 2 / 2 := w1Val_def σ s
      _ = (1 + s) * ((1 - s) * σ ^ 2) / (2 * (1 - s)) := by field_simp [h1m.ne']
      _ = (1 + s) * ((1 + s) * m ^ 2) / (2 * (1 - s)) := by rw [hsub]
      _ = ((1 - s) / 2) * (m * (1 + s) / (1 - s)) ^ 2 := by field_simp [h1m.ne']
      _ = betaVal m σ s * (t - m) ^ 2 := by rw [hβ_eq_half, hu_eq]
  have hw2_u : w2Val σ s / m = betaVal m σ s * (t - m) := by
    calc w2Val σ s / m = ((1 - s) * σ ^ 2) / (2 * m) := by rw [w2Val_def]; ring
      _ = ((1 + s) * m ^ 2) / (2 * m) := by rw [hsub]
      _ = ((1 - s) / 2) * (m * (1 + s) / (1 - s)) := by field_simp [hm.ne', h1m.ne']
      _ = betaVal m σ s * (t - m) := by rw [hβ_eq_half, hu_eq]
  have hm_t : (w2Val σ s / m ^ 2) * t = t - m := by
    have := congrArg (fun x ↦ x * t) (betaVal_eq_one_sub_w2Val_div m σ s)
    rw [hβt_eq_m] at this; linarith
  exact case5_d_zero_dual_aux hb hq hm hu hε rfl hε_ub hw1_u2 hw2_u hm_t hp5_val

/-- Closed-form evaluation $\Pi_l(t) = f_{l5}(t)$ in Case 2c ($b_4 \le t$). -/
theorem innerModeCost_Ici_eq_innerPiece5 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht : innerBreakpoint4 m s ≤ t) :
    innerModeCost (Set.Ici 0) m σ s b q t = innerPiece5 m σ s b q t := by
  have hβ := betaVal_pos h
  have hdisc_nn := case5Disc_nonneg h t
  have hmt : m < t := lt_of_lt_of_le ((mean_lt_innerBreakpoint3 h).trans_le
    (innerBreakpoint3_le_innerBreakpoint4 h)) ht
  rcases eq_or_lt_of_le hdisc_nn with hdisc0 | hdisc_pos
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let ε : ℝ := if b + q = 0 then δ / (2 * betaVal m σ s)
        else min (δ / (2 * betaVal m σ s)) ((b + q) * (t - m) / 8)
      have hε : 0 < ε := by
        dsimp only [ε]; split_ifs with hbq0
        · positivity
        · have hbq_pos : 0 < b + q := lt_of_le_of_ne (add_nonneg hb hq) (Ne.symm hbq0)
          exact lt_min (by positivity) (div_pos (mul_pos hbq_pos (sub_pos.mpr hmt)) (by norm_num))
      have hε_ub : (b + q) * ε ≤ (b + q) ^ 2 * (t - m) / 8 := by
        dsimp only [ε]; split_ifs with hbq0
        · rw [hbq0]; simp
        · have hbq_nn : 0 ≤ b + q := add_nonneg hb hq
          calc (b + q) * min (δ / (2 * betaVal m σ s)) ((b + q) * (t - m) / 8)
              ≤ (b + q) * ((b + q) * (t - m) / 8) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hbq_nn
            _ = (b + q) ^ 2 * (t - m) / 8 := by ring
      obtain ⟨β_d, α, y₁, y₂, hfeas, hobj⟩ :=
        case5_dual_eps_of_d_zero h hb hq hdisc0.symm hε hε_ub
      have hle := (innerModeCost_le_splitPiDualObj ⟨twoPointModeMeasure m σ s,
        twoPointModeMeasure_mem_modeAmbiguitySet_Ici h⟩ hfeas).trans_eq hobj
      have hβε_lt : betaVal m σ s * ε < δ := by
        have hε_le : ε ≤ δ / (2 * betaVal m σ s) := by
          dsimp only [ε]; split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_left hε_le hβ.le
        have hcancel : betaVal m σ s * (δ / (2 * betaVal m σ s)) = δ / 2 := by field_simp [hβ.ne']
        linarith
      linarith
    · rw [← case5_primal_of_d_zero h hdisc0.symm, innerModeCost_def]
      exact le_csSup (bddAbove_innerModeCost m σ s hb hq t)
        (Set.mem_image_of_mem _ (twoPointModeMeasure_mem_modeAmbiguitySet_Ici h))
  · have hd : 0 < Real.sqrt (case5Disc m σ s t / betaVal m σ s) :=
      Real.sqrt_pos_of_pos (div_pos hdisc_pos hβ)
    have hd_sq : betaVal m σ s * Real.sqrt (case5Disc m σ s t / betaVal m σ s) ^ 2 =
        betaVal m σ s * (t - m) ^ 2 + w1Val σ s - 2 * (t - m) * w2Val σ s / m := by
      rw [Real.sq_sqrt (div_nonneg hdisc_nn hβ.le), case5Disc_def]; field_simp [hβ.ne']
    have hw1 := w1Val_pos h
    have hw2 := w2Val_pos h
    have hw1_le_2u : m * w1Val σ s ≤ 2 * (t - m) * w2Val σ s := by
      rw [innerBreakpoint4_eq_w m h.2.1.ne'] at ht
      have hle : m * w1Val σ s / (2 * w2Val σ s) ≤ t - m := by linarith
      have hle' := (div_le_iff₀ (by positivity : 0 < 2 * w2Val σ s)).mp hle
      linarith
    have hβ_w2 : betaVal m σ s + w2Val σ s / m ^ 2 = 1 := by
      rw [betaVal_eq_one_sub_w2Val_div]; ring
    obtain ⟨μ, hμ, hint⟩ := case5_primal_aux (b := b) (q := q) (t := t)
      h.1 hβ hw1 hw2 hd (w1_add_w2 σ s) (w1_sub_w2 σ s)
      hβ_w2 (w2_mul_sum_le_m_sq_w1 h) hw1_le_2u hd_sq (innerPiece5_eq_of_d h.1 hβ hmt)
    obtain ⟨β_d, α, y₁, y₂, hdual, hobj⟩ := case5_dual_aux
      hb hq h.1 hβ hw1 hw2 hd rfl rfl hβ_w2 hw1_le_2u hd_sq (innerPiece5_eq_of_d h.1 hβ hmt)
    exact innerModeCost_eq_of_primal_dual hb hq hμ hint hdual hobj

/-- **Main Closed-Form Inner Cost Formula**: for every `(m, σ, s)` satisfying Assumption 1,
`0 ≤ b`, `0 ≤ q`, and `0 ≤ t`, `innerModeCost (Set.Ici 0) m σ s b q t` equals
`closedFormInnerCost m σ s b q t`. -/
theorem innerModeCost_eq_closedForm_Ici {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    innerModeCost (Set.Ici 0) m σ s b q t = closedFormInnerCost m σ s b q t := by
  by_cases h1 : t ≤ innerBreakpoint1 m
  · rw [closedFormInnerCost_eq_innerPiece1 h1]
    exact innerModeCost_Ici_eq_innerPiece1 h hb hq ht h1
  · push Not at h1
    by_cases h2 : t ≤ innerBreakpoint2 m σ s
    · rw [closedFormInnerCost_eq_innerPiece2 h h1.le h2]
      exact innerModeCost_Ici_eq_innerPiece2 h hb hq h1.le h2
    · push Not at h2
      by_cases h3 : t ≤ innerBreakpoint3 m σ s
      · rw [closedFormInnerCost_eq_innerPiece3 h h2.le h3]
        exact innerModeCost_Ici_eq_innerPiece3 h hb hq h2.le h3
      · push Not at h3
        by_cases h4 : t ≤ innerBreakpoint4 m s
        · rw [closedFormInnerCost_eq_innerPiece4 h h3.le h4]
          exact innerModeCost_Ici_eq_innerPiece4 h hb hq h3.le h4
        · push Not at h4
          rw [closedFormInnerCost_eq_innerPiece5 h h4.le]
          exact innerModeCost_Ici_eq_innerPiece5 h hb hq h4.le

/-- Convexity of `closedFormInnerCost m σ s b q` on `[0, ∞)` under Assumption 1. -/
theorem convexOn_closedFormInnerCost_Ici {m σ s b q : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    ConvexOn ℝ (Set.Ici 0) (closedFormInnerCost m σ s b q) := by
  have hU : (modeAmbiguitySet (Set.Ici 0) m σ s).Nonempty :=
    ⟨twoPointModeMeasure m σ s, twoPointModeMeasure_mem_modeAmbiguitySet_Ici h⟩
  have hconv := convexOn_innerModeCost hb hq hU
  refine ⟨convex_Ici 0, fun x hx y hy a b' ha hb' hab' ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hcomb : 0 ≤ a * x + b' * y := convex_Ici (0 : ℝ) hx hy ha hb' hab'
  have hspec := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb' hab'
  simp only [smul_eq_mul] at hspec ⊢
  rwa [innerModeCost_eq_closedForm_Ici h hb hq hx0,
    innerModeCost_eq_closedForm_Ici h hb hq hy0,
    innerModeCost_eq_closedForm_Ici h hb hq hcomb] at hspec

end Case5AndClosedForm

/-! ### 2. Unconditional Strong Duality and Boundary Non-Attainment on `[0, ∞)` -/

section BoundaryDuality

/-- **Dual Attainment Away from the Boundary Singularity**: on $\Xi = [0, \infty)$, strong duality
with finite dual attainment holds whenever $(s, t) \neq ((\sigma^2 - m^2)/(\sigma^2 + m^2),
m + m(1 + s)/(1 - s))$ or $b + q = 0$. -/
theorem exists_piDual_eq_innerModeCost_Ici_of_not_boundary {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hne : ¬(s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ∧ t = m + m * (1 + s) / (1 - s) ∧
      0 < b + q)) :
    ∃ γ ν κ ζ : ℝ, IsPiDualFeasible (Set.Ici 0) m b q t γ ν κ ζ ∧
      piDualObj m σ s γ ν κ ζ = innerModeCost (Set.Ici 0) m σ s b q t := by
  have exists_split : ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerModeCost (Set.Ici 0) m σ s b q t := by
    by_cases h1 : t ≤ innerBreakpoint1 m
    · rw [innerModeCost_Ici_eq_innerPiece1 h hb hq ht h1]
      exact exists_splitPiDual_innerPiece1 h hb hq ht h1
    · push Not at h1
      by_cases h2 : t ≤ innerBreakpoint2 m σ s
      · rw [innerModeCost_Ici_eq_innerPiece2 h hb hq h1.le h2]
        exact exists_splitPiDual_innerPiece2 h hb hq h2
      · push Not at h2
        by_cases h3 : t ≤ innerBreakpoint3 m σ s
        · rw [innerModeCost_Ici_eq_innerPiece3 h hb hq h2.le h3]
          exact exists_splitPiDual_innerPiece3 h hb hq h2.le h3
        · push Not at h3
          by_cases h4 : t ≤ innerBreakpoint4 m s
          · rw [innerModeCost_Ici_eq_innerPiece4 h hb hq h3.le h4]
            exact exists_splitPiDual_innerPiece4 h hb hq h3.le
          · push Not at h4
            rw [innerModeCost_Ici_eq_innerPiece5 h hb hq h4.le]
            rcases eq_or_lt_of_le (case5Disc_nonneg h t) with hdisc0 | hdisc_pos
            · obtain ⟨hs_eq, ht_eq⟩ := (case5Disc_eq_zero_iff h t).mp hdisc0.symm
              have hbq_zero : b + q = 0 := by
                by_contra hne_bq
                exact hne ⟨hs_eq, ht_eq, lt_of_le_of_ne (add_nonneg hb hq) (Ne.symm hne_bq)⟩
              have hb0 : b = 0 := by linarith
              have hq0 : q = 0 := by linarith
              refine ⟨0, 0, 0, 0, ?_, ?_⟩
              · rw [isSplitPiDualFeasible_iff]
                refine ⟨fun ξ _ _ ↦ ?_, fun ξ _ _ ↦ ?_⟩ <;> simp [hb0, hq0]
              · rw [splitPiDualObj_def, innerPiece5_def, hb0, hq0]; ring
            · have hβ := betaVal_pos h
              have hw1 := w1Val_pos h
              have hw2 := w2Val_pos h
              have hmt : m < t := lt_of_lt_of_le ((mean_lt_innerBreakpoint3 h).trans_le
                (innerBreakpoint3_le_innerBreakpoint4 h)) h4.le
              have hd : 0 < Real.sqrt (case5Disc m σ s t / betaVal m σ s) :=
                Real.sqrt_pos_of_pos (div_pos hdisc_pos hβ)
              have hd_sq : betaVal m σ s * Real.sqrt (case5Disc m σ s t / betaVal m σ s) ^ 2 =
                  betaVal m σ s * (t - m) ^ 2 + w1Val σ s - 2 * (t - m) * w2Val σ s / m := by
                rw [Real.sq_sqrt (div_nonneg hdisc_pos.le hβ.le), case5Disc_def]
                field_simp [hβ.ne']
              have hw1_le_2u : m * w1Val σ s ≤ 2 * (t - m) * w2Val σ s := by
                rw [innerBreakpoint4_eq_w m h.2.1.ne'] at h4
                have hle : m * w1Val σ s / (2 * w2Val σ s) ≤ t - m := by linarith
                have hle' := (div_le_iff₀ (by positivity : 0 < 2 * w2Val σ s)).mp hle
                linarith
              have hβ_w2 : betaVal m σ s + w2Val σ s / m ^ 2 = 1 := by
                rw [betaVal_eq_one_sub_w2Val_div]; ring
              exact case5_dual_aux hb hq h.1 hβ hw1 hw2 hd rfl rfl hβ_w2
                hw1_le_2u hd_sq (innerPiece5_eq_of_d h.1 hβ hmt)
  obtain ⟨β_d, α, y₁, y₂, hfeas, hobj⟩ := exists_split
  exact ⟨β_d - α * m, α, (y₁ + y₂) / 2, (y₁ - y₂) / 2,
    isPiDualFeasible_of_split.mpr hfeas, (piDualObj_of_split m σ s β_d α y₁ y₂).trans hobj⟩

/-- **Unconditional Infimal Strong Duality on `[0, ∞)`**: for every `(m, σ, s)` satisfying
Assumption 1, `0 ≤ b`, `0 ≤ q`, and `0 ≤ t`, `innerModeCost (Set.Ici 0) m σ s b q t` equals the
infimum of `piDualObj m σ s γ ν κ ζ` over all dual-feasible `(γ, ν, κ, ζ)`. -/
theorem innerModeCost_eq_sInf_piDualObj_Ici {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    innerModeCost (Set.Ici 0) m σ s b q t =
      sInf {z | ∃ γ ν κ ζ, IsPiDualFeasible (Set.Ici 0) m b q t γ ν κ ζ ∧
        z = piDualObj m σ s γ ν κ ζ} := by
  let S := {z | ∃ γ ν κ ζ, IsPiDualFeasible (Set.Ici 0) m b q t γ ν κ ζ ∧
    z = piDualObj m σ s γ ν κ ζ}
  have hU : (modeAmbiguitySet (Set.Ici 0) m σ s).Nonempty :=
    ⟨twoPointModeMeasure m σ s, twoPointModeMeasure_mem_modeAmbiguitySet_Ici h⟩
  have hbdd : BddBelow S :=
    ⟨innerModeCost (Set.Ici 0) m σ s b q t, by
      rintro _ ⟨γ, ν, κ, ζ, hfeas, rfl⟩
      exact innerModeCost_le_piDualObj hU hfeas⟩
  have hne : S.Nonempty := by
    refine ⟨piDualObj m σ s (b * t + q * m) q 0 0, b * t + q * m, q, 0, 0, ?_, rfl⟩
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ
    have hm := h.1
    rw [piDualExpr_def, zero_mul, zero_mul, add_zero, add_zero,
      newsvendorCost_eq_max (add_nonneg hb hq)]
    refine max_le ?_ ?_
    · have : 0 ≤ (b + q) * t + q * m := by positivity
      linarith
    · have : 0 ≤ q * m + (b + q) * ξ := by positivity
      linarith
  refine le_antisymm (le_csInf hne fun _ ⟨γ, ν, κ, ζ, hfeas, h_eq⟩ ↦
    h_eq ▸ innerModeCost_le_piDualObj hU hfeas) ?_
  by_cases hbound : s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ∧ t = m + m * (1 + s) / (1 - s) ∧
      0 < b + q
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨hs_eq, ht_eq, hbq_pos⟩ := hbound
    have hβ := betaVal_pos h
    have hb4 : innerBreakpoint4 m s ≤ t := by
      rw [innerBreakpoint4_def, ht_eq]
      have h1m : 0 < 1 - s := by linarith [h.2.2.2]
      have h1p : 0 < 1 + s := by linarith [neg_one_lt_of_isAsymmetricMomentFeasible h]
      have h2 : m * (1 + s) / (1 - s) = 2 * (m * (1 + s) / (2 * (1 - s))) := by
        field_simp [h1m.ne']
      have hnn : 0 ≤ m * (1 + s) / (2 * (1 - s)) := by have := h.1; positivity
      linarith
    have hdisc0 : case5Disc m σ s t = 0 := (case5Disc_eq_zero_iff h t).mpr ⟨hs_eq, ht_eq⟩
    have hmt : m < t := lt_of_lt_of_le ((mean_lt_innerBreakpoint3 h).trans_le
      (innerBreakpoint3_le_innerBreakpoint4 h)) hb4
    let ε : ℝ := min (δ / (2 * betaVal m σ s)) ((b + q) * (t - m) / 8)
    have hε : 0 < ε :=
      lt_min (by positivity) (div_pos (mul_pos hbq_pos (sub_pos.mpr hmt)) (by norm_num))
    have hε_ub : (b + q) * ε ≤ (b + q) ^ 2 * (t - m) / 8 := by
      have hbq_nn : 0 ≤ b + q := add_nonneg hb hq
      calc (b + q) * ε ≤ (b + q) * ((b + q) * (t - m) / 8) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hbq_nn
        _ = (b + q) ^ 2 * (t - m) / 8 := by ring
    obtain ⟨β_d, α, y₁, y₂, hfeas, hobj⟩ :=
      case5_dual_eps_of_d_zero h hb hq hdisc0 hε hε_ub
    have hmem : splitPiDualObj σ s β_d y₁ y₂ ∈ S :=
      ⟨β_d - α * m, α, (y₁ + y₂) / 2, (y₁ - y₂) / 2,
        isPiDualFeasible_of_split.mpr hfeas, (piDualObj_of_split m σ s β_d α y₁ y₂).symm⟩
    have hle := csInf_le hbdd hmem
    have hβε_lt : betaVal m σ s * ε < δ := by
      have hmul := mul_le_mul_of_nonneg_left (min_le_left (δ / (2 * betaVal m σ s))
        ((b + q) * (t - m) / 8)) hβ.le
      have hcancel : betaVal m σ s * (δ / (2 * betaVal m σ s)) = δ / 2 := by field_simp [hβ.ne']
      linarith
    rw [innerModeCost_Ici_eq_innerPiece5 h hb hq hb4]; linarith
  · obtain ⟨γ, ν, κ, ζ, hfeas, hobj⟩ :=
      exists_piDual_eq_innerModeCost_Ici_of_not_boundary h hb hq ht hbound
    rw [← hobj]; exact csInf_le hbdd ⟨γ, ν, κ, ζ, hfeas, rfl⟩

/-- **Boundary Non-Attainment Witness**: at `(m, σ, s, b, q, t) = (10, 10, 0, 20, 30, 20)`,
Assumption 1 holds and `innerModeCost (Set.Ici 0) 10 10 0 20 30 20 = 200`, yet every dual-feasible
`(γ, ν, κ, ζ)` has `200 < piDualObj 10 10 0 γ ν κ ζ`. -/
theorem piDual_not_attained_Ici_boundary_witness :
    IsAsymmetricMomentFeasible 10 10 0 ∧
      innerModeCost (Set.Ici (0 : ℝ)) 10 10 0 20 30 20 = 200 ∧
      ∀ γ ν κ ζ : ℝ, IsPiDualFeasible (Set.Ici (0 : ℝ)) 10 20 30 20 γ ν κ ζ →
        200 < piDualObj 10 10 0 γ ν κ ζ := by
  have hfeas : IsAsymmetricMomentFeasible 10 10 0 := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hcost : innerModeCost (Set.Ici (0 : ℝ)) 10 10 0 20 30 20 = 200 := by
    rw [innerModeCost_eq_closedForm_Ici hfeas (by norm_num) (by norm_num) (by norm_num),
      closedFormInnerCost_def, innerBreakpoint1_def, innerBreakpoint2_def,
      innerBreakpoint3_def, innerBreakpoint4_def]
    simp only [sub_zero, add_zero, div_one, Real.sqrt_one]
    split_ifs with h1 h2 h3 h4 <;>
      [norm_num at h1; norm_num at h2; norm_num at h3; norm_num at h4; skip]
    rw [innerPiece5_def, betaVal_def, w1Val_def, w2Val_def]; norm_num
  refine ⟨hfeas, hcost, fun γ ν κ ζ hdual ↦ ?_⟩
  by_contra hle; push Not at hle
  rw [isPiDualFeasible_iff_split, isSplitPiDualFeasible_iff] at hdual
  rw [piDualObj_eq_split, splitPiDualObj_def, w1Val_def, w2Val_def] at hle
  let β := γ + ν * 10; let α := ν; let y₁ := κ + ζ; let y₂ := κ - ζ
  have hobj_le : β + 50 * y₁ + 50 * y₂ ≤ 200 := by dsimp only [β, y₁, y₂]; linarith
  have h0 := hdual.2 0 (by simp) (by norm_num)
  rw [newsvendorCost_of_ge (by norm_num)] at h0
  have h20 := hdual.1 20 (by simp) (by norm_num)
  rw [newsvendorCost_self] at h20
  have hβ_y2 : 400 ≤ β - 10 * α + 100 * y₂ := by dsimp only [β, α, y₂]; linarith
  have hβ_y1 : 0 ≤ β + 10 * α + 100 * y₁ := by dsimp only [β, α, y₁]; linarith
  have heq_y1 : β + 10 * α + 100 * y₁ = 0 := by linarith
  have hupper : 30 ≤ α + 20 * y₁ := by
    by_contra hlt; push Not at hlt
    let δ : ℝ := (30 - (α + 20 * y₁)) / (|y₁| + 1)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have hpt := hdual.1 (20 + δ) (by simp; linarith) (by linarith)
    rw [newsvendorCost_of_le (by linarith)] at hpt
    have hquad : β + α * (20 + δ - 10) + y₁ * (20 + δ - 10) ^ 2 =
        (β + 10 * α + 100 * y₁) + (α + 20 * y₁) * δ + y₁ * δ ^ 2 := by ring
    change 30 * (20 + δ - 20) ≤ β + α * (20 + δ - 10) + y₁ * (20 + δ - 10) ^ 2 at hpt
    rw [hquad, heq_y1, zero_add] at hpt
    have hy1_le : y₁ * δ ≤ |y₁| * δ := mul_le_mul_of_nonneg_right (le_abs_self y₁) hδ.le
    have hδ_mul : (|y₁| + 1) * δ = 30 - (α + 20 * y₁) := by
      dsimp only [δ]; field_simp [(by positivity : |y₁| + 1 ≠ 0)]
    have hstrict : (α + 20 * y₁) * δ + y₁ * δ ^ 2 < 30 * δ := by nlinarith [sq_pos_of_pos hδ]
    linarith
  have hlower : α + 20 * y₁ ≤ -20 := by
    by_contra hlt; push Not at hlt
    let δ : ℝ := min 5 ((20 + (α + 20 * y₁)) / (|y₁| + 1))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hpt := hdual.1 (20 - δ)
      (by simp; linarith [min_le_left 5 ((20 + (α + 20 * y₁)) / (|y₁| + 1))])
      (by linarith [min_le_left 5 ((20 + (α + 20 * y₁)) / (|y₁| + 1))])
    rw [newsvendorCost_of_ge (by linarith)] at hpt
    have hquad : β + α * (20 - δ - 10) + y₁ * (20 - δ - 10) ^ 2 =
        (β + 10 * α + 100 * y₁) - (α + 20 * y₁) * δ + y₁ * δ ^ 2 := by ring
    change 20 * (20 - (20 - δ)) ≤ β + α * (20 - δ - 10) + y₁ * (20 - δ - 10) ^ 2 at hpt
    rw [hquad, heq_y1, zero_sub] at hpt
    have hy1_le : y₁ * δ ≤ |y₁| * δ := mul_le_mul_of_nonneg_right (le_abs_self y₁) hδ.le
    have hδ_le : (|y₁| + 1) * δ ≤ 20 + (α + 20 * y₁) := by
      have := mul_le_mul_of_nonneg_left
        (min_le_right 5 ((20 + (α + 20 * y₁)) / (|y₁| + 1))) (by positivity : 0 ≤ |y₁| + 1)
      have hcancel : (|y₁| + 1) * ((20 + (α + 20 * y₁)) / (|y₁| + 1)) =
          20 + (α + 20 * y₁) := by
        field_simp [(by positivity : |y₁| + 1 ≠ 0)]
      linarith
    have hstrict : -(α + 20 * y₁) * δ + y₁ * δ ^ 2 < 20 * δ := by nlinarith [sq_pos_of_pos hδ]
    linarith
  linarith

end BoundaryDuality

end Papers.arxiv_2510_10953
