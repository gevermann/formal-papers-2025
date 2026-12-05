module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Mastrianni, Rucha Deshpande, Frank
   W. Samuelson, Yee Lam Elim Thompson, "A Quantitative Framework to Predict Wait-Time Impacts
   Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow", arXiv:2510.27104 (v1),
   https://arxiv.org/abs/2510.27104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27104.Exp2Brain

/-!
# Experiment 2 Traffic-Intensity Monotonicity and High-Traffic Divergence (§5.2)

Formalization under standard Lean axioms of the default-operating-point traffic-intensity
monotonicity and high-traffic divergence results in Experiment 2 (§5.2 line 340, Fig. 7 left) of
Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam Elim Thompson, *A
Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI,
Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp2_default_traffic_mono_and_diverge`: at the OpenFDA average AI-LVO and AI-SDH operating
  points, wait-time savings ($-\Delta W$) for both LVO and SDH are strictly increasing in
  $\rho \in (0, 1)$ across all four workflow regimes and diverge to $-\infty$ as $\rho \to 1^-$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §5.2 (`\label{results:subsubsec:exp2}`, line 340, Fig. 7 left): monotonic savings growth in
  $\rho \in (0, 1)$ and high-traffic divergence at default OpenFDA operating points.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

private lemma rho_div_one_sub_mul_one_sub_strictMono' {a r₁ r₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr1 : 0 ≤ r₁) (hlt : r₁ < r₂) (hr2 : r₂ < 1) :
    r₁ / ((1 - a * r₁) * (1 - r₁)) < r₂ / ((1 - a * r₂) * (1 - r₂)) := by
  have hd1 : 0 < (1 - a * r₁) * (1 - r₁) := mul_pos (by nlinarith) (by linarith)
  have hd2 : 0 < (1 - a * r₂) * (1 - r₂) := mul_pos (by nlinarith) (by linarith)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hid : r₂ * ((1 - a * r₁) * (1 - r₁)) - r₁ * ((1 - a * r₂) * (1 - r₂)) =
      (r₂ - r₁) * (1 - a * r₁ * r₂) := by ring
  have hpos : 0 < (r₂ - r₁) * (1 - a * r₁ * r₂) :=
    mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith

private lemma dneg_ub_bound {pall r₁ r₂ : ℝ} (hpall0 : 0 ≤ pall) (hpall1 : pall < 1)
    (hr1 : 0 < r₁) (hlt : r₁ < r₂) (hr2 : r₂ < 1) :
    pall * r₂ / ((1 - pall * r₂) * (1 - r₂)) - pall * r₁ / ((1 - pall * r₁) * (1 - r₁)) ≤
      ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * (pall / (1 - pall) ^ 2) := by
  have hr1_1 : 0 < 1 - r₁ := by linarith
  have hr2_1 : 0 < 1 - r₂ := by linarith
  have hpar1 : 0 < 1 - pall * r₁ := by nlinarith
  have hpar2 : 0 < 1 - pall * r₂ := by nlinarith
  have dneg_eq :
      pall * r₂ / ((1 - pall * r₂) * (1 - r₂)) - pall * r₁ / ((1 - pall * r₁) * (1 - r₁)) =
        (r₂ - r₁) * pall * (1 - pall * r₁ * r₂) /
          ((1 - pall * r₁) * (1 - pall * r₂) * (1 - r₁) * (1 - r₂)) := by
    have hd1 : (1 - pall * r₁) * (1 - r₁) ≠ 0 := mul_ne_zero hpar1.ne' hr1_1.ne'
    have hd2 : (1 - pall * r₂) * (1 - r₂) ≠ 0 := mul_ne_zero hpar2.ne' hr2_1.ne'
    have hinv : ((1 - pall * r₁) * (1 - pall * r₂) * (1 - r₁) * (1 - r₂)) ≠ 0 := by positivity
    rw [eq_div_iff hinv]
    rw [div_sub_div _ _ hd2 hd1, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd2 hd1)]
    ring
  rw [dneg_eq]
  have hr_eq : (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) * (pall / (1 - pall) ^ 2) =
      (r₂ - r₁) * pall / ((1 - pall) ^ 2 * (1 - r₁) * (1 - r₂)) := by
    have hp_ne : (1 - pall) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hpall1.ne')
    have h12_ne : (1 - r₁) * (1 - r₂) ≠ 0 := mul_ne_zero hr1_1.ne' hr2_1.ne'
    field_simp [hp_ne, h12_ne]
  rw [hr_eq]
  have h1m_nn : 0 ≤ 1 - pall * r₁ * r₂ := by
    have hpr : pall * r₁ ≤ 1 := by nlinarith
    have hpr2 : pall * r₁ * r₂ ≤ 1 := by nlinarith
    linarith
  have hnum_nn : 0 ≤ (r₂ - r₁) * pall := mul_nonneg (sub_nonneg.mpr hlt.le) hpall0
  have hden_pos : 0 < (1 - pall) ^ 2 * (1 - r₁) * (1 - r₂) := by positivity
  refine div_le_div₀ hnum_nn ?_ hden_pos ?_
  · have hpr2_nn : 0 ≤ pall * r₁ * r₂ := mul_nonneg (mul_nonneg hpall0 hr1.le) (hr1.trans hlt).le
    nlinarith
  · have ha : 1 - pall ≤ 1 - pall * r₁ := by nlinarith
    have hb : 1 - pall ≤ 1 - pall * r₂ := by nlinarith
    have h1 : (1 - pall) ^ 2 ≤ (1 - pall * r₁) * (1 - pall * r₂) := by
      rw [sq]; exact mul_le_mul ha hb (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hr1_1 hr2_1).le
    linarith

private lemma second_hier_finite_diff_anti {p₀ pall se r₁ r₂ : ℝ}
    (hp0_0 : 0 < p₀) (hp0_le : p₀ ≤ pall) (hpall_1 : pall < 1)
    (hse_nn : 0 ≤ se) (hse_le : se ≤ 1)
    (hbound : se * (p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2) +
      (1 - se) * pall / (1 - pall) ^ 2 < se)
    (hr1 : 0 < r₁) (hlt : r₁ < r₂) (hr2 : r₂ < 1) :
    se * (1 / ((1 - p₀ * r₂) * (1 - pall * r₂)) - 1) +
      (1 - se) * ((pall * r₂ / (1 - pall * r₂) + r₂) / (1 - r₂)) - r₂ / (1 - r₂) <
    se * (1 / ((1 - p₀ * r₁) * (1 - pall * r₁)) - 1) +
      (1 - se) * ((pall * r₁ / (1 - pall * r₁) + r₁) / (1 - r₁)) - r₁ / (1 - r₁) := by
  have hr1_1 : 0 < 1 - r₁ := by linarith
  have hr2_1 : 0 < 1 - r₂ := by linarith
  have hp0r1 : 0 < 1 - p₀ * r₁ := by nlinarith
  have hp0r2 : 0 < 1 - p₀ * r₂ := by nlinarith
  have hpar1 : 0 < 1 - pall * r₁ := by nlinarith
  have hpar2 : 0 < 1 - pall * r₂ := by nlinarith
  have hid : ∀ r : ℝ, 1 - r ≠ 0 → 1 - pall * r ≠ 0 →
      se * (1 / ((1 - p₀ * r) * (1 - pall * r)) - 1) +
        (1 - se) * ((pall * r / (1 - pall * r) + r) / (1 - r)) - r / (1 - r) =
        se * (1 / ((1 - p₀ * r) * (1 - pall * r)) - 1) - se * (1 / (1 - r) - 1) +
          (1 - se) * (pall * r / ((1 - pall * r) * (1 - r))) := by
    intro r h1 h2; field_simp [h1, h2]; ring
  rw [hid r₁ hr1_1.ne' hpar1.ne', hid r₂ hr2_1.ne' hpar2.ne']
  have dpos_eq :
      1 / ((1 - p₀ * r₂) * (1 - pall * r₂)) - 1 / ((1 - p₀ * r₁) * (1 - pall * r₁)) =
        (r₂ - r₁) * (p₀ * (1 - pall * r₁) + pall * (1 - p₀ * r₂)) /
          ((1 - p₀ * r₁) * (1 - p₀ * r₂) * (1 - pall * r₁) * (1 - pall * r₂)) := by
    have hd1 : (1 - p₀ * r₁) * (1 - pall * r₁) ≠ 0 := mul_ne_zero hp0r1.ne' hpar1.ne'
    have hd2 : (1 - p₀ * r₂) * (1 - pall * r₂) ≠ 0 := mul_ne_zero hp0r2.ne' hpar2.ne'
    have hinv : ((1 - p₀ * r₁) * (1 - p₀ * r₂) * (1 - pall * r₁) * (1 - pall * r₂)) ≠ 0 := by
      positivity
    rw [eq_div_iff hinv, div_sub_div _ _ hd2 hd1, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hd2 hd1)]
    ring
  have hpall0 : 0 ≤ pall := hp0_0.le.trans hp0_le
  have dpos_ub :
      1 / ((1 - p₀ * r₂) * (1 - pall * r₂)) - 1 / ((1 - p₀ * r₁) * (1 - pall * r₁)) ≤
        (r₂ - r₁) * (p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2) := by
    rw [dpos_eq]
    have hnum_nn : 0 ≤ (r₂ - r₁) * (p₀ + pall) :=
      mul_nonneg (sub_nonneg.mpr hlt.le) (add_nonneg hp0_0.le hpall0)
    have hden_pos : 0 < (1 - p₀) ^ 2 * (1 - pall) ^ 2 :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr (hp0_le.trans_lt hpall_1)))
        (sq_pos_of_pos (sub_pos.mpr hpall_1))
    refine div_le_div₀ hnum_nn ?_ hden_pos ?_
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlt.le)
      have hpr1 : 0 ≤ pall * r₁ := mul_nonneg hpall0 hr1.le
      have hp0r2' : 0 ≤ p₀ * r₂ := mul_nonneg hp0_0.le (hr1.trans hlt).le
      nlinarith
    · have ha : 1 - p₀ ≤ 1 - p₀ * r₁ := by nlinarith
      have hb : 1 - p₀ ≤ 1 - p₀ * r₂ := by nlinarith
      have hc : 1 - pall ≤ 1 - pall * r₁ := by nlinarith
      have hd : 1 - pall ≤ 1 - pall * r₂ := by nlinarith
      have h1 : (1 - p₀) ^ 2 ≤ (1 - p₀ * r₁) * (1 - p₀ * r₂) := by
        rw [sq]; exact mul_le_mul ha hb (by linarith) (by linarith)
      have h2 : (1 - pall) ^ 2 ≤ (1 - pall * r₁) * (1 - pall * r₂) := by
        rw [sq]; exact mul_le_mul hc hd (by linarith) (by linarith)
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
  have hdr_pos : 0 < (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) :=
    div_pos (sub_pos.mpr hlt) (mul_pos hr1_1 hr2_1)
  have hr12_le : (1 - r₁) * (1 - r₂) ≤ 1 := by nlinarith
  have dpos_ub' :
      1 / ((1 - p₀ * r₂) * (1 - pall * r₂)) - 1 / ((1 - p₀ * r₁) * (1 - pall * r₁)) ≤
        ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * ((p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2)) := by
    refine dpos_ub.trans ?_
    have hmul : r₂ - r₁ ≤ (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) :=
      (le_div_iff₀ (mul_pos hr1_1 hr2_1)).mpr (by nlinarith)
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (div_nonneg (add_nonneg hp0_0.le hpall0)
        (mul_nonneg (sq_nonneg (1 - p₀)) (sq_nonneg (1 - pall))))
    linarith [show (r₂ - r₁) * (p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2) =
      (r₂ - r₁) * ((p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2)) by ring]
  have dneg_ub := dneg_ub_bound hpall0 hpall_1 hr1 hlt hr2
  have dfifo_eq : 1 / (1 - r₂) - 1 / (1 - r₁) = (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) := by
    field_simp [hr1_1.ne', hr2_1.ne']; ring
  have h1se_nn : 0 ≤ 1 - se := sub_nonneg.mpr hse_le
  have hc1 := mul_le_mul_of_nonneg_left dpos_ub' hse_nn
  have hc2 := mul_le_mul_of_nonneg_left dneg_ub h1se_nn
  have hstrict :
      ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) *
          (se * (p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2) +
            (1 - se) * pall / (1 - pall) ^ 2) <
        ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * se :=
    mul_lt_mul_of_pos_left hbound hdr_pos
  have hcomb :
      se * (1 / ((1 - p₀ * r₂) * (1 - pall * r₂)) - 1 / ((1 - p₀ * r₁) * (1 - pall * r₁))) +
        (1 - se) * (pall * r₂ / ((1 - pall * r₂) * (1 - r₂)) -
          pall * r₁ / ((1 - pall * r₁) * (1 - r₁))) <
        se * (1 / (1 - r₂) - 1 / (1 - r₁)) := by
    have hrhs : se * (1 / (1 - r₂) - 1 / (1 - r₁)) = ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * se := by
      rw [dfifo_eq]; ring
    rw [hrhs]
    have hre1 : se * (((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) *
          ((p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2))) +
        (1 - se) * (((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * (pall / (1 - pall) ^ 2)) =
        ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) *
          (se * (p₀ + pall) / ((1 - p₀) ^ 2 * (1 - pall) ^ 2) +
            (1 - se) * pall / (1 - pall) ^ 2) := by ring
    linarith
  linarith

private lemma first_hier_finite_diff_anti {p₀ pall se r₁ r₂ : ℝ}
    (hp0_0 : 0 < p₀) (hp0_le : p₀ ≤ pall) (hpall_1 : pall < 1)
    (hse_nn : 0 ≤ se) (hse_le : se ≤ 1)
    (hbound : se * p₀ / (1 - p₀) ^ 2 + (1 - se) * pall / (1 - pall) ^ 2 < se)
    (hr1 : 0 < r₁) (hlt : r₁ < r₂) (hr2 : r₂ < 1) :
    se * (1 / (1 - p₀ * r₂) - 1) +
      (1 - se) * ((pall * r₂ / (1 - pall * r₂) + r₂) / (1 - r₂)) - r₂ / (1 - r₂) <
    se * (1 / (1 - p₀ * r₁) - 1) +
      (1 - se) * ((pall * r₁ / (1 - pall * r₁) + r₁) / (1 - r₁)) - r₁ / (1 - r₁) := by
  have hr1_1 : 0 < 1 - r₁ := by linarith
  have hr2_1 : 0 < 1 - r₂ := by linarith
  have hp0r1 : 0 < 1 - p₀ * r₁ := by nlinarith
  have hp0r2 : 0 < 1 - p₀ * r₂ := by nlinarith
  have hpar1 : 0 < 1 - pall * r₁ := by nlinarith
  have hpar2 : 0 < 1 - pall * r₂ := by nlinarith
  have hid : ∀ r : ℝ, 1 - r ≠ 0 → 1 - pall * r ≠ 0 →
      se * (1 / (1 - p₀ * r) - 1) +
        (1 - se) * ((pall * r / (1 - pall * r) + r) / (1 - r)) - r / (1 - r) =
        se * (1 / (1 - p₀ * r) - 1) - se * (1 / (1 - r) - 1) +
          (1 - se) * (pall * r / ((1 - pall * r) * (1 - r))) := by
    intro r h1 h2; field_simp [h1, h2]; ring
  rw [hid r₁ hr1_1.ne' hpar1.ne', hid r₂ hr2_1.ne' hpar2.ne']
  have dpos_eq : 1 / (1 - p₀ * r₂) - 1 / (1 - p₀ * r₁) =
      (r₂ - r₁) * p₀ / ((1 - p₀ * r₁) * (1 - p₀ * r₂)) := by
    field_simp [hp0r1.ne', hp0r2.ne']; ring
  have dpos_ub : 1 / (1 - p₀ * r₂) - 1 / (1 - p₀ * r₁) ≤
      ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * (p₀ / (1 - p₀) ^ 2) := by
    rw [dpos_eq]
    have hsub : (r₂ - r₁) * p₀ / ((1 - p₀ * r₁) * (1 - p₀ * r₂)) ≤
        (r₂ - r₁) * p₀ / (1 - p₀) ^ 2 := by
      refine div_le_div_of_nonneg_left (by nlinarith [sub_pos.mpr hlt])
        (sq_pos_of_pos (sub_pos.mpr (hp0_le.trans_lt hpall_1))) ?_
      have ha : 1 - p₀ ≤ 1 - p₀ * r₁ := by nlinarith
      have hb : 1 - p₀ ≤ 1 - p₀ * r₂ := by nlinarith
      rw [sq]; exact mul_le_mul ha hb (by linarith) (by linarith)
    refine hsub.trans ?_
    have hr12_le : (1 - r₁) * (1 - r₂) ≤ 1 := by nlinarith
    have hmul : r₂ - r₁ ≤ (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) :=
      (le_div_iff₀ (mul_pos hr1_1 hr2_1)).mpr (by nlinarith)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (div_nonneg hp0_0.le (sq_nonneg (1 - p₀)))
    linarith [show (r₂ - r₁) * p₀ / (1 - p₀) ^ 2 = (r₂ - r₁) * (p₀ / (1 - p₀) ^ 2) by ring]
  have dneg_ub := dneg_ub_bound (hp0_0.le.trans hp0_le) hpall_1 hr1 hlt hr2
  have dfifo_eq : 1 / (1 - r₂) - 1 / (1 - r₁) = (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) := by
    field_simp [hr1_1.ne', hr2_1.ne']; ring
  have hdr_pos : 0 < (r₂ - r₁) / ((1 - r₁) * (1 - r₂)) :=
    div_pos (sub_pos.mpr hlt) (mul_pos hr1_1 hr2_1)
  have h1se_nn : 0 ≤ 1 - se := sub_nonneg.mpr hse_le
  have hc1 := mul_le_mul_of_nonneg_left dpos_ub hse_nn
  have hc2 := mul_le_mul_of_nonneg_left dneg_ub h1se_nn
  have hstrict :
      ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) *
          (se * p₀ / (1 - p₀) ^ 2 + (1 - se) * pall / (1 - pall) ^ 2) <
        ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * se :=
    mul_lt_mul_of_pos_left hbound hdr_pos
  have hcomb :
      se * (1 / (1 - p₀ * r₂) - 1 / (1 - p₀ * r₁)) +
        (1 - se) * (pall * r₂ / ((1 - pall * r₂) * (1 - r₂)) -
          pall * r₁ / ((1 - pall * r₁) * (1 - r₁))) <
        se * (1 / (1 - r₂) - 1 / (1 - r₁)) := by
    have hrhs : se * (1 / (1 - r₂) - 1 / (1 - r₁)) = ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * se := by
      rw [dfifo_eq]; ring
    rw [hrhs]
    have hre1 : se * (((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * (p₀ / (1 - p₀) ^ 2)) +
        (1 - se) * (((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) * (pall / (1 - pall) ^ 2)) =
        ((r₂ - r₁) / ((1 - r₁) * (1 - r₂))) *
          (se * p₀ / (1 - p₀) ^ 2 + (1 - se) * pall / (1 - pall) ^ 2) := by ring
    linarith
  linarith

private lemma second_hier_waitDiff_alg' (S p₀ pall se ρ : ℝ) (h1ρ : 1 - ρ ≠ 0)
    (h1p0 : 1 - p₀ * ρ ≠ 0) (h1pall' : 1 - ρ * pall ≠ 0) :
    (S * (1 / ((1 - p₀ * ρ) * (1 - pall * ρ)) - 1) - S * ρ / (1 - ρ)) * se +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - se) =
      S * ρ * (pall + se * (p₀ - 1) - p₀ * pall * ρ) /
        ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p0, h1pall']; ring

/-- Experiment 2 default-point traffic-intensity monotonicity and divergence (§5.2 line 340,
Fig. 7 left): at OpenFDA average AI-LVO and AI-SDH operating points, mean wait-time savings
($-\Delta W$) for both LVO and SDH strictly increase in $\rho \in (0, 1)$ across all four workflow
regimes and diverge to $-\infty$ as $\rho \to 1^-$. -/
theorem exp2_default_traffic_mono_and_diverge :
    StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
        (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      Tendsto (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
        (𝓝[<] 1) atBot ∧
      Tendsto (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (𝓝[<] 1) atBot := by
  obtain ⟨_, _, _, hp0_val, hp1_val, hall_val⟩ := exp2Default_probs
  have hall_lt1 : exp2DefaultWorkflow.allPosProb < 1 := by rw [hall_val]; norm_num
  have hp0_pos : 0 < exp2DefaultWorkflow.triagePosProb 0 := by rw [hp0_val]; norm_num
  have hp1_pos : 0 < exp2DefaultWorkflow.triagePosProb 1 := by rw [hp1_val]; norm_num
  have hall_pos : 0 < exp2DefaultWorkflow.allPosProb := by rw [hall_val]; norm_num
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hforms : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 =
        -(brainReadTime * (fdaLvoSens - exp2DefaultWorkflow.allPosProb)) *
          (ρ / ((1 - exp2DefaultWorkflow.allPosProb * ρ) * (1 - ρ))) ∧
      exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1 =
        -(brainReadTime * (fdaSdhSens - exp2DefaultWorkflow.allPosProb)) *
          (ρ / ((1 - exp2DefaultWorkflow.allPosProb * ρ) * (1 - ρ))) ∧
      exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0 =
        brainReadTime * (fdaLvoSens * (1 / (1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) - 1) +
          (1 - fdaLvoSens) *
            ((exp2DefaultWorkflow.allPosProb * ρ / (1 - exp2DefaultWorkflow.allPosProb * ρ) + ρ) /
              (1 - ρ)) - ρ / (1 - ρ)) ∧
      exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1 =
        brainReadTime * (fdaSdhSens *
            (1 / ((1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) *
              (1 - exp2DefaultWorkflow.allPosProb * ρ)) - 1) +
          (1 - fdaSdhSens) *
            ((exp2DefaultWorkflow.allPosProb * ρ / (1 - exp2DefaultWorkflow.allPosProb * ρ) + ρ) /
              (1 - ρ)) - ρ / (1 - ρ)) := by
    intro ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime = ρ := div_mul_cancel₀ ρ hS.ne'
    obtain ⟨hf0, hf1, hh0, hh1⟩ := exp2_preemp_waitDiff_formulas fdaLvoSens fdaLvoSpec fdaSdhSens
      fdaSdhSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
      (exp2DefaultWorkflow_eq ▸ hp0_pos) (exp2DefaultWorkflow_eq ▸ hp1_pos)
      (exp2DefaultWorkflow_eq ▸ hall_lt1) hlam (hmul.trans_lt hρ.2)
    rw [← exp2DefaultWorkflow_eq, hmul] at hf0 hf1 hh0 hh1
    have h1p0 : 1 - exp2DefaultWorkflow.triagePosProb 0 * ρ ≠ 0 := by
      rw [hp0_val]; nlinarith [hρ.1, hρ.2]
    have h1pall : 1 - ρ * exp2DefaultWorkflow.allPosProb ≠ 0 := by
      rw [hall_val]; nlinarith [hρ.1, hρ.2]
    have h1pall' : 1 - exp2DefaultWorkflow.allPosProb * ρ ≠ 0 := by rw [mul_comm]; exact h1pall
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
    refine ⟨by rw [hf0]; ring, by rw [hf1]; ring, hh0, ?_⟩
    rw [hh1, ← second_hier_waitDiff_alg' brainReadTime (exp2DefaultWorkflow.triagePosProb 0)
      exp2DefaultWorkflow.allPosProb fdaSdhSens ρ h1ρ h1p0 h1pall]
    ring
  have hpp0 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hforms r₁ hr₁).1, (hforms r₂ hr₂).1]
    have hc : 0 < brainReadTime * (fdaLvoSens - exp2DefaultWorkflow.allPosProb) := by
      rw [hall_val, fdaLvoSens_def, brainReadTime_def]; norm_num
    have hf := rho_div_one_sub_mul_one_sub_strictMono' hall_pos.le hall_lt1 hr₁.1.le hlt hr₂.2
    nlinarith
  have hpp1 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hforms r₁ hr₁).2.1, (hforms r₂ hr₂).2.1]
    have hc : 0 < brainReadTime * (fdaSdhSens - exp2DefaultWorkflow.allPosProb) := by
      rw [hall_val, fdaSdhSens_def, brainReadTime_def]; norm_num
    have hf := rho_div_one_sub_mul_one_sub_strictMono' hall_pos.le hall_lt1 hr₁.1.le hlt hr₂.2
    nlinarith
  have hp0_le : exp2DefaultWorkflow.triagePosProb 0 ≤ exp2DefaultWorkflow.allPosProb := by
    rw [hp0_val, hall_val]; norm_num
  have hph0 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 0) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hforms r₁ hr₁).2.2.1, (hforms r₂ hr₂).2.2.1]
    have hbound : fdaLvoSens * exp2DefaultWorkflow.triagePosProb 0 /
        (1 - exp2DefaultWorkflow.triagePosProb 0) ^ 2 +
        (1 - fdaLvoSens) * exp2DefaultWorkflow.allPosProb /
          (1 - exp2DefaultWorkflow.allPosProb) ^ 2 < fdaLvoSens := by
      rw [hp0_val, hall_val, fdaLvoSens_def]; norm_num
    exact mul_lt_mul_of_pos_left
      (first_hier_finite_diff_anti hp0_pos hp0_le hall_lt1 fdaLvoSens_mem_Icc.1
        fdaLvoSens_mem_Icc.2 hbound hr₁.1 hlt hr₂.2) hS
  have hph1 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hforms r₁ hr₁).2.2.2, (hforms r₂ hr₂).2.2.2]
    have hbound : fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 +
          exp2DefaultWorkflow.allPosProb) /
        ((1 - exp2DefaultWorkflow.triagePosProb 0) ^ 2 *
          (1 - exp2DefaultWorkflow.allPosProb) ^ 2) +
        (1 - fdaSdhSens) * exp2DefaultWorkflow.allPosProb /
          (1 - exp2DefaultWorkflow.allPosProb) ^ 2 < fdaSdhSens := by
      rw [hp0_val, hall_val, fdaSdhSens_def]; norm_num
    exact mul_lt_mul_of_pos_left
      (second_hier_finite_diff_anti hp0_pos hp0_le hall_lt1 fdaSdhSens_mem_Icc.1
        fdaSdhSens_mem_Icc.2 hbound hr₁.1 hlt hr₂.2) hS
  obtain ⟨hg0, hπ0⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 0
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  rw [← exp2DefaultWorkflow_eq] at hg0 hπ0 hg1 hπ1
  have hnp_p0 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.nonPreempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hall_lt1 hg0 hπ0
    have h2 := exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hall_lt1 hg0 hπ0
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hneg := (exp2_default_both_save (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).1
    have hdec := hpp0 hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have hnp_p1 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.nonPreempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hall_lt1 hg1 hπ1
    have h2 := exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hall_lt1 hg1 hπ1
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hneg := (exp2_default_both_save (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.1
    have hdec := hpp1 hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have hnp_h0 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.nonPreempHierWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hg0 hπ0
    have h2 := exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hg0 hπ0
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hneg := (exp2_default_both_save (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.2.1
    have hdec := hph0 hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have hnp_h1 : StrictAntiOn (fun ρ ↦ exp2DefaultWorkflow.nonPreempHierWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hg1 hπ1
    have h2 := exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hg1 hπ1
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hneg := (exp2_default_both_save (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.2.2.1
    have hdec := hph1 hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have ht_inv : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h : ContinuousAt (fun ρ : ℝ ↦ 1 - ρ) 1 := continuousAt_const.sub continuousAt_id
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact sub_pos.mpr hρ⟩
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have ht_bot0 : Tendsto (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 0) (𝓝[<] 1) atBot := by
    have ht_lin : Tendsto (fun ρ : ℝ ↦
        brainReadTime * ((1 - fdaLvoSens) * (exp2DefaultWorkflow.allPosProb * ρ /
          (1 - exp2DefaultWorkflow.allPosProb * ρ) + ρ) - ρ) +
        (1 - ρ) * (brainReadTime *
          (fdaLvoSens * (1 / (1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) - 1))))
        (𝓝[<] 1) (𝓝 (brainReadTime *
          ((1 - fdaLvoSens) * (exp2DefaultWorkflow.allPosProb /
            (1 - exp2DefaultWorkflow.allPosProb) + 1) - 1))) := by
      have hp0_ne : 1 - exp2DefaultWorkflow.triagePosProb 0 * 1 ≠ 0 := by rw [hp0_val]; norm_num
      have hpa_ne : 1 - exp2DefaultWorkflow.allPosProb * 1 ≠ 0 := by rw [hall_val]; norm_num
      have hcont : ContinuousAt (fun ρ : ℝ ↦
          brainReadTime * ((1 - fdaLvoSens) * (exp2DefaultWorkflow.allPosProb * ρ /
            (1 - exp2DefaultWorkflow.allPosProb * ρ) + ρ) - ρ) +
          (1 - ρ) * (brainReadTime *
            (fdaLvoSens * (1 / (1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) - 1)))) 1 := by
        fun_prop (disch := assumption)
      simpa only [mul_one, sub_self, zero_mul, add_zero] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_neg : brainReadTime *
        ((1 - fdaLvoSens) * (exp2DefaultWorkflow.allPosProb /
          (1 - exp2DefaultWorkflow.allPosProb) + 1) - 1) < 0 := by
      rw [hall_val, fdaLvoSens_def, brainReadTime_def]; norm_num
    have hneg_tend : Tendsto (fun ρ : ℝ ↦
        -(brainReadTime * ((1 - fdaLvoSens) * (exp2DefaultWorkflow.allPosProb * ρ /
            (1 - exp2DefaultWorkflow.allPosProb * ρ) + ρ) - ρ) +
          (1 - ρ) * (brainReadTime *
            (fdaLvoSens * (1 / (1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) - 1)))) *
          (1 - ρ)⁻¹) (𝓝[<] 1) atTop :=
      ht_lin.neg.pos_mul_atTop (neg_pos.mpr hlim_neg) ht_inv
    refine (Filter.tendsto_neg_atTop_atBot.comp hneg_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
    dsimp only [Function.comp_def]
    rw [(hforms ρ hρ).2.2.1]
    field_simp [h1ρ]; ring
  have ht_bot1 : Tendsto (fun ρ ↦ exp2DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 1) (𝓝[<] 1) atBot := by
    have ht_lin : Tendsto (fun ρ : ℝ ↦
        brainReadTime * ρ * (exp2DefaultWorkflow.allPosProb +
          fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 - 1) -
          exp2DefaultWorkflow.triagePosProb 0 * exp2DefaultWorkflow.allPosProb * ρ) /
        ((1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) *
          (1 - exp2DefaultWorkflow.allPosProb * ρ)))
        (𝓝[<] 1)
        (𝓝 (brainReadTime * (exp2DefaultWorkflow.allPosProb +
            fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 - 1) -
            exp2DefaultWorkflow.triagePosProb 0 * exp2DefaultWorkflow.allPosProb) /
          ((1 - exp2DefaultWorkflow.triagePosProb 0) * (1 - exp2DefaultWorkflow.allPosProb)))) := by
      have hp0_ne : 1 - exp2DefaultWorkflow.triagePosProb 0 * 1 ≠ 0 := by rw [hp0_val]; norm_num
      have hpa_ne : 1 - exp2DefaultWorkflow.allPosProb * 1 ≠ 0 := by rw [hall_val]; norm_num
      have hden_ne : (1 - exp2DefaultWorkflow.triagePosProb 0 * 1) *
          (1 - exp2DefaultWorkflow.allPosProb * 1) ≠ 0 := mul_ne_zero hp0_ne hpa_ne
      have hcont : ContinuousAt (fun ρ : ℝ ↦
          brainReadTime * ρ * (exp2DefaultWorkflow.allPosProb +
            fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 - 1) -
            exp2DefaultWorkflow.triagePosProb 0 * exp2DefaultWorkflow.allPosProb * ρ) /
          ((1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) *
            (1 - exp2DefaultWorkflow.allPosProb * ρ))) 1 := by
        fun_prop (disch := assumption)
      simpa only [mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_neg : brainReadTime * (exp2DefaultWorkflow.allPosProb +
          fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 - 1) -
          exp2DefaultWorkflow.triagePosProb 0 * exp2DefaultWorkflow.allPosProb) /
        ((1 - exp2DefaultWorkflow.triagePosProb 0) * (1 - exp2DefaultWorkflow.allPosProb)) < 0 := by
      rw [hp0_val, hall_val, fdaSdhSens_def, brainReadTime_def]; norm_num
    have hpos_tend : Tendsto (fun ρ : ℝ ↦
        -(brainReadTime * ρ * (exp2DefaultWorkflow.allPosProb +
            fdaSdhSens * (exp2DefaultWorkflow.triagePosProb 0 - 1) -
            exp2DefaultWorkflow.triagePosProb 0 * exp2DefaultWorkflow.allPosProb * ρ) /
          ((1 - exp2DefaultWorkflow.triagePosProb 0 * ρ) *
            (1 - exp2DefaultWorkflow.allPosProb * ρ))) * (1 - ρ)⁻¹) (𝓝[<] 1) atTop :=
      ht_lin.neg.pos_mul_atTop (neg_pos.mpr hlim_neg) ht_inv
    refine (Filter.tendsto_neg_atTop_atBot.comp hpos_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime = ρ := div_mul_cancel₀ ρ hS.ne'
    obtain ⟨-, -, -, hh1⟩ := exp2_preemp_waitDiff_formulas fdaLvoSens fdaLvoSpec fdaSdhSens
      fdaSdhSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
      (exp2DefaultWorkflow_eq ▸ hp0_pos) (exp2DefaultWorkflow_eq ▸ hp1_pos)
      (exp2DefaultWorkflow_eq ▸ hall_lt1) hlam (hmul.trans_lt hρ.2)
    rw [← exp2DefaultWorkflow_eq, hmul] at hh1
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
    dsimp only [Function.comp_def]
    rw [hh1]; field_simp [h1ρ]
  exact ⟨hpp0, hpp1, hph0, hph1, hnp_p0, hnp_p1, hnp_h0, hnp_h1, ht_bot0, ht_bot1⟩

end Papers.arxiv_2510_27104
