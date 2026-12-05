module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.SingularIntegralLimits

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Integral Corner Growth Bounds (Lemma 3)

This module formalizes Lemma 3 of Section 3.1 of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex
method for solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351`), proved under standard Lean axioms.

## Main declarations

* `exists_bound_circleIntegral_near_corner_general`, `exists_bound_circleIntegral_near_corner`
  (`\label{IneqOmegMoDiffPract}`, `\eqref{EstIntCtNearCps}`): uniform corner-weight bounds near
  each corner point `X j`.

## Source correspondence

Formalizes Lemma 3 (`\label{IneqOmegMoDiffPract}`, `\eqref{EstIntCtNearCps}`) in Section 3.1 of
`main.tex` (`arXiv:2504.17351v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 1: Lemma 3 — Growth Bound Near Corner Points -/

section Lemma3

private lemma nonneg_ite_div {A a b : ℝ} (p : Prop) [Decidable p]
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ A * (if p then a / b else 0) :=
  mul_nonneg hA (by split_ifs <;> [exact div_nonneg ha hb; exact le_rfl])

private lemma lemma3_out_ring_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {c r₀ R γ γ' : ℝ}
    (hc : 0 ≤ c) (hγ'_nn : 0 ≤ γ') (hr₀_lt : r₀ < mathcalR0 X / 4)
    (hR_pos : 0 < R) (hR_le : R ≤ r₀ / 2) {j : Fin m} {Z S : ℂ}
    (hR_eq : R = ‖Z - X j‖) (hR_cal : mathcalR X Z = R)
    (hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (h_dom_pt : ‖Ω S Z‖ ≤ c * ((max (mathcalR X S) (mathcalR X Z)) ^ γ' /
      (mathcalR X S) ^ (γ + γ')))
    (h_out : ‖S - X j‖ ≤ (7 / 8) * R ∨ (9 / 8) * R < ‖S - X j‖) :
    ‖Ω S Z / (S - Z)‖ ≤
      (8 * c * R ^ (γ' - 1)) * (if ‖S - X j‖ ≤ (7 / 8) * R then ‖S - X j‖ ^ (-(γ + γ')) else 0) +
      (9 * c) * (if (9 / 8) * R < ‖S - X j‖ then ‖S - X j‖ ^ (-(1 + γ)) else 0) +
      ((4 / mathcalR0 X) * c * 2 ^ γ') * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ + γ')) := by
  have hR0_pos : 0 < mathcalR0 X := by linarith [hR_pos, hR_le, hr₀_lt]
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS_mem.2
  have h1_nn : 0 ≤ (8 * c * R ^ (γ' - 1)) *
      (if ‖S - X j‖ ≤ (7 / 8) * R then ‖S - X j‖ ^ (-(γ + γ')) else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> positivity)
  have h2_nn : 0 ≤ (9 * c) *
      (if (9 / 8) * R < ‖S - X j‖ then ‖S - X j‖ ^ (-(1 + γ)) else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> positivity)
  have h3_nn : 0 ≤ ((4 / mathcalR0 X) * c * 2 ^ γ') * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ + γ')) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rcases h_out with hle | hgt
  · have hRS_eq : mathcalR X S = ‖S - X j‖ :=
      (mathcalR_eq_norm_sub_of_lt (by linarith : ‖S - X j‖ < mathcalR0 X / 2)).1
    have hmax : max (mathcalR X S) (mathcalR X Z) = R := by
      rw [hRS_eq, hR_cal]; exact max_eq_right (by linarith)
    have hSZ : R / 8 ≤ ‖S - Z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub Z S (X j); rw [norm_sub_rev Z S] at this; linarith
    have hbd : ‖Ω S Z / (S - Z)‖ ≤ (8 * c * R ^ (γ' - 1)) * ‖S - X j‖ ^ (-(γ + γ')) := by
      rw [norm_div]
      calc ‖Ω S Z‖ / ‖S - Z‖
          ≤ (c * (R ^ γ' / ‖S - X j‖ ^ (γ + γ'))) / (R / 8) := by
            rw [hmax, hRS_eq] at h_dom_pt
            exact div_le_div₀ (by positivity) h_dom_pt (by positivity) hSZ
        _ = _ := by rw [Real.rpow_sub hR_pos, Real.rpow_one, Real.rpow_neg (norm_nonneg _)]; ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; linarith
  · by_cases hmid : ‖S - X j‖ ≤ mathcalR0 X / 2
    · have hRS_eq : mathcalR X S = ‖S - X j‖ := (mathcalR_eq_norm_sub_of_le hmid).1
      have hmax : max (mathcalR X S) (mathcalR X Z) = ‖S - X j‖ := by
        rw [hRS_eq, hR_cal]; exact max_eq_left (by linarith)
      have hSXj_pos : 0 < ‖S - X j‖ := by linarith
      have hSZ : (1 / 9) * ‖S - X j‖ ≤ ‖S - Z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub S Z (X j); linarith
      have hbd : ‖Ω S Z / (S - Z)‖ ≤ (9 * c) * ‖S - X j‖ ^ (-(1 + γ)) := by
        rw [norm_div]
        calc ‖Ω S Z‖ / ‖S - Z‖
            ≤ (c * (‖S - X j‖ ^ γ' / ‖S - X j‖ ^ (γ + γ'))) / ((1 / 9) * ‖S - X j‖) := by
              rw [hmax, hRS_eq] at h_dom_pt
              exact div_le_div₀ (by positivity) h_dom_pt (by positivity) hSZ
          _ = _ := by
              rw [Real.rpow_neg hSXj_pos.le, Real.rpow_add hSXj_pos, Real.rpow_add hSXj_pos,
                Real.rpow_one]
              field_simp [hSXj_pos.ne', (Real.rpow_pos_of_pos hSXj_pos γ).ne',
                (Real.rpow_pos_of_pos hSXj_pos γ').ne']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; linarith
    · have hSZ : mathcalR0 X / 4 ≤ ‖S - Z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub S Z (X j); linarith
      have hmax : max (mathcalR X S) (mathcalR X Z) ≤ 2 :=
        max_le (mathcalR_le_two hm hX (sphere_subset_closedBall hS_mem.1))
          (by linarith [mathcalR0_le_two hX])
      have hnum : (max (mathcalR X S) (mathcalR X Z)) ^ γ' ≤ 2 ^ γ' :=
        Real.rpow_le_rpow (le_max_of_le_left hRS_pos.le) hmax hγ'_nn
      have hbd : ‖Ω S Z / (S - Z)‖ ≤ ((4 / mathcalR0 X) * c * 2 ^ γ') *
          (mathcalR X S) ^ (-(γ + γ')) := by
        rw [norm_div]
        calc ‖Ω S Z‖ / ‖S - Z‖
            ≤ (c * (2 ^ γ' / (mathcalR X S) ^ (γ + γ'))) / (mathcalR0 X / 4) :=
              div_le_div₀ (by positivity) (h_dom_pt.trans (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hnum (by positivity)) hc)) (by positivity) hSZ
          _ = _ := by rw [Real.rpow_neg hRS_pos.le]; ring
      linarith [hbd.trans (mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S)
        (by positivity))]

private lemma lemma3_small_delta_pt_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    {c γ γ' K_dom R r_star δ : ℝ} (hc : 0 ≤ c) (hγ_pos : 0 < γ) (hγ'_nn : 0 ≤ γ')
    (hR0_pos : 0 < mathcalR0 X) (hR_pos : 0 < R) (hR_lt : R < mathcalR0 X / 8)
    (hK_dom : K_dom = (9 / 8) ^ γ' / (7 / 8) ^ (γ + γ'))
    (hr_star_pos : 0 < r_star) (hr_star_gt : (15 / 16) * R < r_star)
    (hδ_pos : 0 < δ) (hδ_lt : δ < R / 16)
    {ω₁ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η)
    (j : Fin m) {Z Z_star S : ℂ} (hZ_ball : Z ∈ ball (0 : ℂ) 1)
    (hR_eq : R = ‖Z - X j‖) (hR_cal : mathcalR X Z = R) (hδ_eq : δ = ‖Z - Z_star‖)
    (hZ_star_eq : Z_star = nearestCirclePt Z) (hr_star_eq : r_star = mathcalR X Z_star)
    (hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hS_ne_Z_star : S ≠ Z_star)
    (hdom_S : ‖Ω S Z‖ ≤ c * ((max (mathcalR X S) R) ^ γ' / (mathcalR X S) ^ (γ + γ')))
    (h_ring_dom : ∀ {T S : ℂ}, (7 / 8) * R ≤ mathcalR X T → mathcalR X T ≤ (9 / 8) * R →
      (7 / 8) * R < ‖S - X j‖ → ‖S - X j‖ ≤ (9 / 8) * R →
      ‖Ω S T‖ ≤ c * ((max (mathcalR X S) (mathcalR X T)) ^ γ' / (mathcalR X S) ^ (γ + γ')) →
      ‖Ω S T‖ ≤ c * K_dom / R ^ γ)
    (hbdry_pt : ∀ S' ∈ sphere (0 : ℂ) 1 \ cornerSet X, S' = S →
      ‖Ω S' Z_star‖ ≤ c * ((max (mathcalR X S') r_star) ^ γ' / (mathcalR X S') ^ (γ + γ')) *
        min (ω₁ ‖S' - Z_star‖ / ω₁ (r_star / 2)) 1)
    (hdiff_pt : ‖S - Z_star‖ ≤ r_star / 2 → 2 * δ ≤ ‖S - Z_star‖ →
      ‖Ω S Z - Ω S Z_star‖ ≤ c * (1 / r_star ^ γ) * (δ / ‖S - Z_star‖)) :
    ‖Ω S Z / (S - Z)‖ ≤
      ((((8 * c * R ^ (γ' - 1) *
            (if ‖S - X j‖ ≤ (7 / 8) * R then ‖S - X j‖ ^ (-(γ + γ')) else 0) +
          9 * c * (if (9 / 8) * R < ‖S - X j‖ then ‖S - X j‖ ^ (-(1 + γ)) else 0)) +
          (4 / mathcalR0 X) * c * 2 ^ γ' * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ + γ'))) +
          (16 * c * K_dom / R ^ (1 + γ)) *
            (if ‖S - X j‖ ≤ (9 / 8) * R then (1 : ℝ) else 0)) +
          (2 * π * c * K_dom / R ^ γ) *
            (if ‖S - Z_star‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0)) +
          (2 * c * (16 / 15) ^ γ * δ / R ^ γ) *
            (if 2 * δ < ‖S - Z_star‖ then ‖S - Z_star‖ ^ (-2 : ℝ) else 0) +
          (2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2))) *
            (if ‖S - Z_star‖ ≤ r_star / 2 then ω₁ ‖S - Z_star‖ / ‖S - Z_star‖ else 0) := by
  have hK_dom_nn : 0 ≤ K_dom := by rw [hK_dom]; positivity
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS_mem.2
  have hSZ_star_pos : 0 < ‖S - Z_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hS_ne_Z_star)
  have hω₁_star_pos : 0 < ω₁ (r_star / 2) := hω₁_pos _ (half_pos hr_star_pos)
  have h3a_nn : 0 ≤ (16 * c * K_dom / R ^ (1 + γ)) *
      (if ‖S - X j‖ ≤ (9 / 8) * R then (1 : ℝ) else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have h3b_nn : 0 ≤ (2 * π * c * K_dom / R ^ γ) *
      (if ‖S - Z_star‖ ≤ 2 * δ then 1 / (2 * π * δ) else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> positivity)
  have h3c_nn : 0 ≤ (2 * c * (16 / 15) ^ γ * δ / R ^ γ) *
      (if 2 * δ < ‖S - Z_star‖ then ‖S - Z_star‖ ^ (-2 : ℝ) else 0) :=
    mul_nonneg (by positivity) (by split_ifs <;> positivity)
  have h3d_nn := nonneg_ite_div (‖S - Z_star‖ ≤ r_star / 2)
    (by positivity : 0 ≤ 2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2)))
    (hω₁_pos _ hSZ_star_pos).le hSZ_star_pos.le
  by_cases h_in : (7 / 8) * R < ‖S - X j‖ ∧ ‖S - X j‖ ≤ (9 / 8) * R
  · have h124_nn : 0 ≤ ((8 * c * R ^ (γ' - 1) *
        (if ‖S - X j‖ ≤ (7 / 8) * R then ‖S - X j‖ ^ (-(γ + γ')) else 0) +
        9 * c * (if (9 / 8) * R < ‖S - X j‖ then ‖S - X j‖ ^ (-(1 + γ)) else 0)) +
        (4 / mathcalR0 X) * c * 2 ^ γ' * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ + γ'))) := by
      refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))
        (mul_nonneg (by positivity) (by split_ifs <;> positivity)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (norm_nonneg _) _))
    have hSZ_star_lb : (1 / 2) * ‖S - Z_star‖ ≤ ‖S - Z‖ := by
      have htri := (norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ_ball) hS_mem.1).2
      rw [← hZ_star_eq] at htri; linarith
    have hδ_le_SZ : δ ≤ ‖S - Z‖ := by
      rw [hδ_eq, hZ_star_eq]
      exact (norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ_ball) hS_mem.1).1
    have hdom_bd := h_ring_dom (by linarith) (by linarith) h_in.1 h_in.2 (hR_cal ▸ hdom_S)
    by_cases h_far : r_star / 2 < ‖S - Z_star‖
    · have hSZ : R / 16 ≤ ‖S - Z‖ := by linarith
      have hbd3a : ‖Ω S Z / (S - Z)‖ ≤ 16 * c * K_dom / R ^ (1 + γ) := by
        rw [norm_div]
        exact (div_le_div₀ (by positivity) hdom_bd (by positivity) hSZ).trans_eq (by
          rw [Real.rpow_add hR_pos, Real.rpow_one]; ring)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h_in.2 h, mul_one]
      exact (hbd3a.trans (le_add_of_nonneg_of_le h124_nn le_rfl)).trans
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
          h3b_nn) h3c_nn) h3d_nn)
    · have h_close : ‖S - Z_star‖ ≤ r_star / 2 := not_lt.1 h_far
      by_cases h2δ : ‖S - Z_star‖ ≤ 2 * δ
      · have hbd3b : ‖Ω S Z / (S - Z)‖ ≤ (2 * π * c * K_dom / R ^ γ) * (1 / (2 * π * δ)) := by
          rw [norm_div]
          exact (div_le_div₀ (by positivity) hdom_bd hδ_pos hδ_le_SZ).trans_eq (by
            field_simp [Real.pi_ne_zero, hδ_pos.ne'])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2δ h]
        exact hbd3b.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_nonneg_of_le (add_nonneg h124_nn h3a_nn) le_rfl) h3c_nn) h3d_nn)
      · have h2δ_gt : 2 * δ < ‖S - Z_star‖ := lt_of_not_ge h2δ
        have hdiff := hdiff_pt h_close h2δ_gt.le
        have hr_pow : 1 / r_star ^ γ ≤ (16 / 15) ^ γ / R ^ γ := by
          rw [one_div_le (Real.rpow_pos_of_pos hr_star_pos γ) (by positivity), one_div_div]
          have hinv : (16 / 15 : ℝ) ^ γ * (15 / 16 : ℝ) ^ γ = 1 := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
          calc R ^ γ / (16 / 15 : ℝ) ^ γ
              = ((16 / 15 : ℝ) ^ γ * (15 / 16 : ℝ) ^ γ * R ^ γ) / (16 / 15 : ℝ) ^ γ := by
                  rw [hinv, one_mul]
            _ = ((15 / 16) * R) ^ γ := by
                  rw [Real.mul_rpow (by positivity) hR_pos.le]
                  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 16 / 15) γ).ne']
            _ ≤ r_star ^ γ := Real.rpow_le_rpow (by positivity) hr_star_gt.le hγ_pos.le
        have hd1 : ‖Ω S Z - Ω S Z_star‖ ≤
            c * ((16 / 15) ^ γ / R ^ γ) * (δ / ‖S - Z_star‖) :=
          hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow hc)
            (div_nonneg hδ_pos.le hSZ_star_pos.le))
        have hbd_diff : ‖(Ω S Z - Ω S Z_star) / (S - Z)‖ ≤
            (2 * c * (16 / 15) ^ γ * δ / R ^ γ) * ‖S - Z_star‖ ^ (-2 : ℝ) := by
          rw [norm_div, Real.rpow_neg hSZ_star_pos.le, Real.rpow_two]
          have hnum_nn : 0 ≤ c * ((16 / 15) ^ γ / R ^ γ) * (δ / ‖S - Z_star‖) := by positivity
          have hden_pos : 0 < (1 / 2) * ‖S - Z_star‖ := by positivity
          calc ‖Ω S Z - Ω S Z_star‖ / ‖S - Z‖
              ≤ (c * ((16 / 15) ^ γ / R ^ γ) * (δ / ‖S - Z_star‖)) / ((1 / 2) * ‖S - Z_star‖) :=
                div_le_div₀ hnum_nn hd1 hden_pos hSZ_star_lb
            _ = (2 * c * (16 / 15) ^ γ * δ / R ^ γ) * (‖S - Z_star‖ ^ 2)⁻¹ := by ring
        have hbd_star_bdry : ‖Ω S Z_star‖ ≤
            (c * K_dom / R ^ γ) * min (ω₁ ‖S - Z_star‖ / ω₁ (r_star / 2)) 1 := by
          have h0 := hbdry_pt S hS_mem rfl
          have hRS_eq : mathcalR X S = ‖S - X j‖ :=
            (mathcalR_eq_norm_sub_of_lt (by linarith : ‖S - X j‖ < mathcalR0 X / 2)).1
          have hfac : c * ((max (mathcalR X S) r_star) ^ γ' / (mathcalR X S) ^ (γ + γ')) ≤
              c * K_dom / R ^ γ := by
            have hr_star_lt : r_star ≤ (9 / 8) * R := by
              have htri := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z_star Z)).1
              rw [norm_sub_rev Z_star Z, ← hδ_eq, ← hr_star_eq, hR_cal] at htri; linarith
            have hmax : max (mathcalR X S) r_star ≤ (9 / 8) * R :=
              max_le (by linarith) hr_star_lt
            have hden : ((7 / 8) * R) ^ (γ + γ') ≤ (mathcalR X S) ^ (γ + γ') :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            calc c * ((max (mathcalR X S) r_star) ^ γ' / (mathcalR X S) ^ (γ + γ'))
                ≤ c * (((9 / 8) * R) ^ γ' / ((7 / 8) * R) ^ (γ + γ')) :=
                  mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
                    (Real.rpow_le_rpow (le_max_of_le_left hRS_pos.le) hmax hγ'_nn)
                    (by positivity) hden) hc
              _ = c * K_dom / R ^ γ := by
                  rw [hK_dom, Real.mul_rpow (by positivity) hR_pos.le,
                    Real.mul_rpow (by positivity) hR_pos.le, Real.rpow_add hR_pos]
                  field_simp [(Real.rpow_pos_of_pos hR_pos γ).ne',
                    (Real.rpow_pos_of_pos hR_pos γ').ne']
          exact h0.trans (mul_le_mul_of_nonneg_right hfac (le_min (div_nonneg
            (hω₁_pos _ hSZ_star_pos).le hω₁_star_pos.le) zero_le_one))
        have hbd3d : ‖Ω S Z_star / (S - Z)‖ ≤
            (2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2))) * (ω₁ ‖S - Z_star‖ / ‖S - Z_star‖) := by
          rw [norm_div]
          have hmin := hbd_star_bdry.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by positivity))
          have hnum_nn : 0 ≤ (c * K_dom / R ^ γ) * (ω₁ ‖S - Z_star‖ / ω₁ (r_star / 2)) := by
            have := hω₁_pos _ hSZ_star_pos; positivity
          have hden_pos : 0 < (1 / 2) * ‖S - Z_star‖ := by positivity
          calc ‖Ω S Z_star‖ / ‖S - Z‖
              ≤ ((c * K_dom / R ^ γ) * (ω₁ ‖S - Z_star‖ / ω₁ (r_star / 2))) /
                  ((1 / 2) * ‖S - Z_star‖) :=
                div_le_div₀ hnum_nn hmin hden_pos hSZ_star_lb
            _ = _ := by ring
        have htri := (norm_add_le ((Ω S Z - Ω S Z_star) / (S - Z)) (Ω S Z_star / (S - Z))).trans
          (add_le_add hbd_diff hbd3d)
        rw [show (Ω S Z - Ω S Z_star) / (S - Z) + Ω S Z_star / (S - Z) = Ω S Z / (S - Z)
          by ring] at htri
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2δ_gt h,
          ite_eq_left_iff.mpr fun h ↦ absurd h_close h]
        linarith
  · rw [not_and_or, not_lt, not_le] at h_in
    have h124 := lemma3_out_ring_bound hm hX hc hγ'_nn (by linarith : R * 2 < mathcalR0 X / 4)
      hR_pos (by linarith) hR_eq hR_cal hS_mem (hR_cal ▸ hdom_S) h_in
    exact h124.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg le_rfl h3a_nn) h3b_nn) h3c_nn) h3d_nn)

private lemma exists_bound_circleIntegral_near_corner_at {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c : ℝ} (hc : 0 ≤ c) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ γ' : ℝ} (hγ_pos : 0 < γ) (hγ'_nn : 0 ≤ γ') (hγγ'_lt : γ + γ' < 1)
    {ω₁ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁ η / η ≤ C_d * ω₁ ε)
    (j : Fin m)
    (h_dom : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) r₀ (X j),
      ‖Ω S Z‖ ≤ c * ((max (mathcalR X S) (mathcalR X Z)) ^ γ' / (mathcalR X S) ^ (γ + γ')))
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ‖Ω S T‖ ≤ c * ((max (mathcalR X S) (mathcalR X T)) ^ γ' / (mathcalR X S) ^ (γ + γ')) *
        min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ c * (1 / (mathcalR X Z₀) ^ γ) * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    ∃ C ≥ 0, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
      CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 ∧
        ‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ γ := by
  have hR0_pos : 0 < mathcalR0 X := by linarith
  have hR0_le2 := mathcalR0_le_two hX
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := hω₁_dini
  let K_dom : ℝ := (9 / 8) ^ γ' / (7 / 8) ^ (γ + γ')
  let C₁ : ℝ := 8 * c * π / (1 - (γ + γ'))
  let C₂ : ℝ := 9 * c * (2 * (π / 2) ^ (1 + γ) / γ)
  let C₃ : ℝ := c * K_dom * (18 * π + 2 * π + 8 * C_d) + 2 * c * (16 / 15) ^ γ * (π ^ 2 / 4)
  let C₄ : ℝ :=
    (4 / mathcalR0 X) * c * 2 ^ (γ + γ') * (m * (π / (1 - (γ + γ')) * 2 ^ (1 - (γ + γ'))))
  let C : ℝ := C₁ + C₂ + C₃ + C₄
  have h1γγ' : 0 < 1 - (γ + γ') := sub_pos.2 hγγ'_lt
  have hK_dom_nn : 0 ≤ K_dom := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hC₄_nn : 0 ≤ C₄ := by positivity
  refine ⟨C, by positivity, fun Z hZ ↦ ?_⟩
  set R : ℝ := mathcalR X Z
  have hZ_ball : Z ∈ ball (0 : ℂ) 1 := hZ.1
  have hR_le : R ≤ r₀ / 2 := (mathcalR_le_norm_sub X Z j).trans (mem_closedDiskAt_iff.1 hZ).2
  have hR_eq : R = ‖Z - X j‖ :=
    (mathcalR_eq_norm_sub_of_lt ((mem_closedDiskAt_iff.1 hZ).2.trans_lt (by linarith))).1
  have hR_pos : 0 < R := (mathcalR_pos_iff hm Z).2 fun hmem ↦ by
    obtain ⟨k, rfl⟩ := (mem_cornerSet_iff X Z).1 hmem
    linarith [mem_sphere_zero_iff_norm.1 (hX k), mem_ball_zero_iff.1 hZ_ball]
  have hcZ : CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 := by
    refine circleIntegrable_div_sub_of_mem_ball hm hX hZ_ball (hΩ_meas Z hZ_ball) (by positivity)
      hγγ'_lt (c := c * 2 ^ γ') fun S hS ↦ (h_dom S hS Z ⟨hZ_ball, by linarith⟩).trans ?_
    have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
    have hmax : max (mathcalR X S) R ≤ 2 :=
      max_le (mathcalR_le_two hm hX (sphere_subset_closedBall hS.1)) (by linarith)
    calc c * ((max (mathcalR X S) R) ^ γ' / (mathcalR X S) ^ (γ + γ'))
        ≤ c * (2 ^ γ' / (mathcalR X S) ^ (γ + γ')) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow (le_max_of_le_left hRS_pos.le) hmax
            hγ'_nn) (by positivity)) hc
      _ = _ := by ring
  refine ⟨hcZ, ?_⟩
  have hZ_r₀ : Z ∈ closedDiskAt (ball (0 : ℂ) 1) r₀ (X j) :=
    ⟨hZ_ball, (mem_closedDiskAt_iff.1 hZ).2.trans (half_le_self hr₀_pos.le)⟩
  have hγγ'_nn : 0 ≤ γ + γ' := by positivity
  have hb1 := mul_circleInt_le (by positivity : 0 ≤ 8 * c * R ^ (γ' - 1))
    (integral_indicator_closedDiskAt_norm_sub_rpow_neg_le (hX j) hγγ'_nn hγγ'_lt
      (r := (7 / 8) * R) (by positivity))
  have hb2 := mul_circleInt_le (by positivity : 0 ≤ 9 * c)
    (integral_indicator_compl_closedDiskAt_norm_sub_rpow_neg_le (hX j)
      (by linarith : 1 < 1 + γ) (r := (9 / 8) * R) (by positivity))
  have hsum_ci := circleIntegrable_sum_rpow_neg hX hγγ'_nn hγγ'_lt
  have hsum_le : ∫ θ in (0 : ℝ)..(2 * π), ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-(γ + γ')) ≤
      m * (π / (1 - (γ + γ')) * 2 ^ (1 - (γ + γ'))) := by
    rw [hsum_ci.2]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hc_k := integral_indicator_closedDiskAt_norm_sub_rpow_neg_le (hX k) hγγ'_nn hγγ'_lt
      (r := 2) (by norm_num)
    refine (le_of_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)).trans hc_k.2
    have h1 := norm_sub_le (circleMap 0 1 θ) (X k)
    rw [norm_circleMap_zero, abs_one, mem_sphere_zero_iff_norm.1 (hX k)] at h1
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : ‖circleMap 0 1 θ - X k‖ ≤ 2) h).symm
  have hb4 := mul_circleInt_le (by positivity : 0 ≤ (4 / mathcalR0 X) * c * 2 ^ γ')
    ⟨hsum_ci.1, hsum_le⟩
  have hb124 := circleInt_pair (circleInt_pair hb1 hb2) hb4
  have hb1_R : 8 * c * R ^ (γ' - 1) * (π / (1 - (γ + γ')) * ((7 / 8) * R) ^ (1 - (γ + γ'))) ≤
      C₁ / R ^ γ := by
    have h78 : ((7 / 8) * R) ^ (1 - (γ + γ')) ≤ R ^ (1 - (γ + γ')) := by
      rw [Real.mul_rpow (by positivity) hR_pos.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hR_pos.le _)
        (Real.rpow_le_one (by positivity) (by norm_num) (sub_nonneg.2 hγγ'_lt.le))
    have hrp : R ^ (γ' - 1) * R ^ (1 - (γ + γ')) = 1 / R ^ γ := by
      rw [← Real.rpow_add hR_pos, show (γ' - 1) + (1 - (γ + γ')) = -γ by ring,
        Real.rpow_neg hR_pos.le, one_div]
    calc _ ≤ 8 * c * R ^ (γ' - 1) * (π / (1 - (γ + γ')) * R ^ (1 - (γ + γ'))) := by gcongr
      _ = (8 * c * π / (1 - (γ + γ'))) * (R ^ (γ' - 1) * R ^ (1 - (γ + γ'))) := by ring
      _ = C₁ / R ^ γ := by rw [hrp]; dsimp [C₁]; ring
  have hb2_R : 9 * c * (2 * (π / 2) ^ (1 + γ) / (1 + γ - 1) * ((9 / 8) * R) ^ (1 - (1 + γ))) ≤
      C₂ / R ^ γ := by
    have h98 : ((9 / 8) * R) ^ (-γ) ≤ 1 / R ^ γ := by
      rw [Real.mul_rpow (by positivity) hR_pos.le, Real.rpow_neg hR_pos.le, ← one_div]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    have hcalc : (9 : ℝ) * c * (2 * (π / 2) ^ (1 + γ) / γ * ((9 / 8) * R) ^ (-γ)) ≤ C₂ / R ^ γ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h98 (by positivity))
        (by positivity)).trans_eq (by dsimp [C₂]; ring)
    simpa [show (1 : ℝ) + γ - 1 = γ by ring, show (1 : ℝ) - (1 + γ) = -γ by ring] using hcalc
  have hb4_R : (4 / mathcalR0 X) * c * 2 ^ γ' * (m * (π / (1 - (γ + γ')) * 2 ^ (1 - (γ + γ')))) ≤
      C₄ / R ^ γ := by
    have hR2 : R ^ γ ≤ 2 ^ γ := Real.rpow_le_rpow hR_pos.le (by linarith) hγ_pos.le
    calc _ ≤ (4 / mathcalR0 X) * c * 2 ^ γ' * (m * (π / (1 - (γ + γ')) * 2 ^ (1 - (γ + γ')))) *
            (2 ^ γ / R ^ γ) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg m)
            (mul_nonneg (div_nonneg Real.pi_pos.le (sub_pos.2 hγγ'_lt).le)
            (Real.rpow_nonneg zero_le_two _)))) ((one_le_div (Real.rpow_pos_of_pos hR_pos γ)).2 hR2)
      _ = C₄ / R ^ γ := by dsimp [C₄]; rw [Real.rpow_add two_pos]; ring
  have h_ring_dom : ∀ {T S : ℂ}, (7 / 8) * R ≤ mathcalR X T → mathcalR X T ≤ (9 / 8) * R →
      (7 / 8) * R < ‖S - X j‖ → ‖S - X j‖ ≤ (9 / 8) * R →
      ‖Ω S T‖ ≤ c * ((max (mathcalR X S) (mathcalR X T)) ^ γ' / (mathcalR X S) ^ (γ + γ')) →
      ‖Ω S T‖ ≤ c * K_dom / R ^ γ := by
    intro T S hT1 hT2 hS1 hS2 hbd
    have hRS_eq : mathcalR X S = ‖S - X j‖ :=
      (mathcalR_eq_norm_sub_of_lt (by linarith : ‖S - X j‖ < mathcalR0 X / 2)).1
    have hmax : max (mathcalR X S) (mathcalR X T) ≤ (9 / 8) * R := max_le (by linarith) hT2
    have hden : ((7 / 8) * R) ^ (γ + γ') ≤ (mathcalR X S) ^ (γ + γ') :=
      Real.rpow_le_rpow (by positivity) (by linarith) hγγ'_nn
    have hfrac : (max (mathcalR X S) (mathcalR X T)) ^ γ' / (mathcalR X S) ^ (γ + γ') ≤
        K_dom / R ^ γ := by
      calc _ ≤ ((9 / 8) * R) ^ γ' / ((7 / 8) * R) ^ (γ + γ') :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow (le_max_of_le_right (by linarith)) hmax
              hγ'_nn) (by positivity) hden
        _ = ((9 / 8) ^ γ' / (7 / 8) ^ (γ + γ')) * (R ^ γ' / R ^ (γ + γ')) := by
            rw [Real.mul_rpow (by positivity) hR_pos.le, Real.mul_rpow (by positivity) hR_pos.le]
            ring
        _ = K_dom / R ^ γ := by
            dsimp [K_dom]; rw [Real.rpow_add hR_pos]
            field_simp [(Real.rpow_pos_of_pos hR_pos γ).ne',
              (Real.rpow_pos_of_pos hR_pos γ').ne']
    exact (hbd.trans (mul_le_mul_of_nonneg_left hfrac hc)).trans_eq (by ring)
  let Z_star : ℂ := nearestCirclePt Z
  have hZ_star_sph : Z_star ∈ sphere (0 : ℂ) 1 := nearestCirclePt_mem_sphere Z
  let δ : ℝ := ‖Z - Z_star‖
  have hδ_pos : 0 < δ := by
    dsimp [δ, Z_star]
    rw [norm_sub_nearestCirclePt (ball_subset_closedBall hZ_ball)]
    exact sub_pos.2 (mem_ball_zero_iff.1 hZ_ball)
  have hδ_le_R : δ ≤ R := by
    dsimp [δ, Z_star]
    rw [hR_eq, norm_sub_rev Z (X j)]
    exact (norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ_ball) (hX j)).1
  by_cases hδ : R / 16 ≤ δ
  · have hb3 := mul_circleInt_le (by positivity : 0 ≤ 16 * c * K_dom / R ^ (1 + γ))
      (integral_indicator_closedDiskAt_le (hX j) (r := (9 / 8) * R) (by positivity))
    have hG := circleInt_pair hb124 hb3
    refine ((norm_circleIntegral_le_of_ae_bound hcZ hG.1 ?_).trans hG.2).trans ?_
    · filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
      set S := circleMap 0 1 θ
      have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hS_sph, hθ⟩
      have h3_nn : 0 ≤ (16 * c * K_dom / R ^ (1 + γ)) *
          (if ‖S - X j‖ ≤ (9 / 8) * R then (1 : ℝ) else 0) :=
        mul_nonneg (by positivity) (by split_ifs <;> norm_num)
      by_cases h_in : (7 / 8) * R < ‖S - X j‖ ∧ ‖S - X j‖ ≤ (9 / 8) * R
      · have hSZ : R / 16 ≤ ‖S - Z‖ :=
          hδ.trans ((norm_sub_nearestCirclePt_le (ball_subset_closedBall hZ_ball) hS_sph).1)
        have hdom_S := h_ring_dom (by linarith) (by linarith) h_in.1 h_in.2 (h_dom S hS_mem Z hZ_r₀)
        have hbd3 : ‖Ω S Z / (S - Z)‖ ≤ 16 * c * K_dom / R ^ (1 + γ) := by
          rw [norm_div]
          exact (div_le_div₀ (by positivity) hdom_S (by positivity) hSZ).trans_eq (by
            rw [Real.rpow_add hR_pos, Real.rpow_one]; ring)
        have h124_nn : 0 ≤ (((8 * c * R ^ (γ' - 1)) *
            (if ‖S - X j‖ ≤ (7 / 8) * R then ‖S - X j‖ ^ (-(γ + γ')) else 0) +
            (9 * c) * (if (9 / 8) * R < ‖S - X j‖ then ‖S - X j‖ ^ (-(1 + γ)) else 0)) +
            ((4 / mathcalR0 X) * c * 2 ^ γ') * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ + γ'))) := by
          refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))
            (mul_nonneg (by positivity) (by split_ifs <;> positivity)))
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (norm_nonneg _) _))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h_in.2 h, mul_one]; linarith
      · rw [not_and_or, not_lt, not_le] at h_in
        have h124 := lemma3_out_ring_bound hm hX hc hγ'_nn hr₀_lt hR_pos hR_le hR_eq rfl
          hS_mem (h_dom S hS_mem Z hZ_r₀) h_in
        exact le_add_of_le_of_nonneg h124 h3_nn
    · have hb3_R : (16 * c * K_dom / R ^ (1 + γ)) * (π * ((9 / 8) * R)) ≤ C₃ / R ^ γ := by
        have h_extra1 : 0 ≤ c * K_dom * (2 * π + 8 * C_d) := by positivity
        have h_extra2 : 0 ≤ 2 * c * (16 / 15) ^ γ * (π ^ 2 / 4) := by positivity
        calc _ = (18 * π * c * K_dom) / R ^ γ := by
              rw [Real.rpow_add hR_pos, Real.rpow_one]
              field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hR_pos γ).ne']; ring
          _ ≤ C₃ / R ^ γ := div_le_div_of_nonneg_right (by dsimp [C₃]; linarith)
              (Real.rpow_nonneg hR_pos.le γ)
      calc _ ≤ C₁ / R ^ γ + C₂ / R ^ γ + C₄ / R ^ γ + C₃ / R ^ γ :=
            add_le_add (add_le_add (add_le_add hb1_R hb2_R) hb4_R) hb3_R
        _ = C / R ^ γ := by dsimp [C]; ring
  · have hδ_lt : δ < R / 16 := lt_of_not_ge hδ
    have hZ_star_X_lt : ‖Z_star - X j‖ < (17 / 16) * R := by
      have := norm_sub_le_norm_sub_add_norm_sub Z_star Z (X j)
      rw [norm_sub_rev Z_star Z, ← hR_eq] at this; linarith
    have hZ_star_X_gt : (15 / 16) * R < ‖Z_star - X j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub Z Z_star (X j); linarith
    have hZ_star_mem : Z_star ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j} :=
      ⟨⟨hZ_star_sph, by linarith⟩, fun h ↦ by
        rw [Set.mem_singleton_iff] at h; rw [h] at hZ_star_X_gt; simp at hZ_star_X_gt; linarith⟩
    let r_star : ℝ := mathcalR X Z_star
    have hr_star_eq : r_star = ‖Z_star - X j‖ :=
      (mathcalR_eq_norm_sub_of_lt (by linarith : ‖Z_star - X j‖ < mathcalR0 X / 2)).1
    have hr_star_pos : 0 < r_star := by linarith
    have hZ_disk : Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (r_star / 4) Z_star :=
      ⟨ball_subset_closedBall hZ_ball, by change δ ≤ r_star / 4; linarith⟩
    have hb3a := mul_circleInt_le (by positivity : 0 ≤ 16 * c * K_dom / R ^ (1 + γ))
      (integral_indicator_closedDiskAt_le (hX j) (r := (9 / 8) * R) (by positivity))
    have hb3b := circleInt_closedDiskAt_inv_le hZ_star_sph
      (by positivity : 0 ≤ 2 * π * c * K_dom / R ^ γ) hδ_pos
    have hb3c := mul_circleInt_le (by positivity : 0 ≤ 2 * c * (16 / 15) ^ γ * δ / R ^ γ)
      (integral_indicator_compl_closedDiskAt_norm_sub_rpow_neg_le hZ_star_sph (p := 2) one_lt_two
        (r := 2 * δ) (by positivity))
    have hr_star_half_pos : 0 < r_star / 2 := half_pos hr_star_pos
    have hr_star_half_lt : r_star / 2 < r₀ / 2 := by linarith
    have hω₁_star_pos : 0 < ω₁ (r_star / 2) := hω₁_pos _ hr_star_half_pos
    have hb3d := mul_circleInt_le (by positivity : 0 ≤ 2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2)))
      (integral_indicator_closedDiskAt_modulus_div_norm_le_exact hω₁_pos hω₁_mono hZ_star_sph
        (R := r_star / 2) hr_star_half_pos (by linarith) (hω₁_int.mono_set (by
          rw [uIcc_of_le hr_star_half_pos.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
          exact Icc_subset_Icc le_rfl (by linarith))))
    have hG := circleInt_pair (circleInt_pair (circleInt_pair (circleInt_pair hb124 hb3a) hb3b)
      hb3c) hb3d
    have hfin_bad : ({Z_star} ∪ cornerSet X).Finite := by
      rw [cornerSet_def]; exact (Set.finite_singleton Z_star).union (Set.finite_range X)
    refine ((norm_circleIntegral_le_of_ae_bound hcZ hG.1 ?_).trans hG.2).trans ?_
    · filter_upwards [ae_circleMap_notMem_finite hfin_bad] with θ hθ
      set S := circleMap 0 1 θ
      have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
        ⟨circleMap_mem_sphere 0 zero_le_one θ, fun h ↦ hθ (Or.inr h)⟩
      exact lemma3_small_delta_pt_bound hm hX hc hγ_pos hγ'_nn hR0_pos hR_pos (by linarith) rfl
        hr_star_pos (by linarith) hδ_pos hδ_lt hω₁_pos j hZ_ball hR_eq rfl rfl rfl rfl
        hS_mem (fun h ↦ hθ (Or.inl (by simp [h]))) (h_dom S hS_mem Z hZ_r₀) h_ring_dom
        (fun S' hS' _ ↦ h_bdry S' hS' Z_star hZ_star_mem)
        fun hcl h2δ ↦ h_diff Z_star hZ_star_mem Z hZ_disk S ⟨hS_mem.1, hcl⟩ h2δ
    · have hb3a_R : (16 * c * K_dom / R ^ (1 + γ)) * (π * ((9 / 8) * R)) ≤
          18 * π * c * K_dom / R ^ γ := le_of_eq (by
        rw [Real.rpow_add hR_pos, Real.rpow_one]
        field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hR_pos γ).ne']; ring)
      have hb3c_R : (2 * c * (16 / 15) ^ γ * δ / R ^ γ) *
          (2 * (π / 2) ^ (2 : ℝ) / ((2 : ℝ) - 1) * (2 * δ) ^ (1 - (2 : ℝ))) ≤
          2 * c * (16 / 15) ^ γ * (π ^ 2 / 4) / R ^ γ := le_of_eq (by
        rw [show (1 : ℝ) - (2 : ℝ) = -1 by ring, Real.rpow_neg_one, Real.rpow_two]
        field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hR_pos γ).ne']; ring)
      have hb3d_R : (2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2))) *
          (4 * ∫ η in (0 : ℝ)..(r_star / 2), ω₁ η / η) ≤ 8 * C_d * c * K_dom / R ^ γ := by
        have hdini := hC_d (r_star / 2) ⟨hr_star_half_pos, hr_star_half_lt⟩
        have hω := hω₁_star_pos.ne'
        calc _ ≤ (2 * c * K_dom / (R ^ γ * ω₁ (r_star / 2))) * (4 * (C_d * ω₁ (r_star / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdini (by norm_num))
                (by positivity)
          _ = _ := by field_simp [hω, (Real.rpow_pos_of_pos hR_pos γ).ne']; ring
      have htot := add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add hb1_R hb2_R) hb4_R) hb3a_R)
        (le_refl (2 * π * c * K_dom / R ^ γ))) hb3c_R) hb3d_R
      exact htot.trans_eq (by dsimp [C, C₃]; ring)

/-- **Lemma 3 (general nonnegative-exponent form)** (`\label{IneqOmegMoDiffPract}`,
`\eqref{EstIntCtNearCps}`): near each corner point `X j`, for all
`Z ∈ closedDiskAt (ball 0 1) (r₀ / 2) (X j)`, the singular integral
`∮ S in C(0, 1), Ω S Z / (S - Z)` satisfies the corner growth bound
`‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ (γ j)` for `0 < γ j`, `0 ≤ γ' j`,
and `γ j + γ' j < 1`. -/
theorem exists_bound_circleIntegral_near_corner_general {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ γ' : Fin m → ℝ} (hγ_pos : ∀ j, 0 < γ j) (hγ'_nn : ∀ j, 0 ≤ γ' j)
    (hγγ'_lt : ∀ j, γ j + γ' j < 1)
    {ω₁ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁ η / η ≤ C_d * ω₁ ε)
    (h_dom : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) r₀ (X j),
      ‖Ω S Z‖ ≤ c * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
        (mathcalR X S) ^ (γ j + γ' j)))
    (h_bdry : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ‖Ω S T‖ ≤ c * ((max (mathcalR X S) (mathcalR X T)) ^ (γ' j) /
        (mathcalR X S) ^ (γ j + γ' j)) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ c * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    ∃ C ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
      CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 ∧
        ‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ (γ j) := by
  have hc : 0 ≤ c := by
    let j₀ : Fin m := ⟨0, hm⟩
    obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
    let t : ℝ := min (r₀ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr₀_pos) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let Z₀ : ℂ := (1 - t) • X j₀
    have hZ₀_mem : Z₀ ∈ closedDiskAt (ball (0 : ℂ) 1) r₀ (X j₀) := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
          mem_sphere_zero_iff_norm.1 (hX j₀), mul_one]; linarith
      · rw [show Z₀ - X j₀ = (-t) • X j₀ by simp [Z₀, Complex.real_smul]; ring]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
          mem_sphere_zero_iff_norm.1 (hX j₀), mul_one]; exact (min_le_left _ _).trans (by linarith)
    have hRS₀ : 0 < mathcalR X S₀ := (mathcalR_pos_iff hm S₀).2 hS₀.2
    have hpow_pos : 0 < (max (mathcalR X S₀) (mathcalR X Z₀)) ^ (γ' j₀) /
        (mathcalR X S₀) ^ (γ j₀ + γ' j₀) :=
      div_pos (Real.rpow_pos_of_pos (lt_max_of_lt_left hRS₀) _) (Real.rpow_pos_of_pos hRS₀ _)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h_dom j₀ S₀ hS₀ Z₀ hZ₀_mem)) hpow_pos
  choose C hC_nn hC using fun j ↦ exists_bound_circleIntegral_near_corner_at hm hX hΩ_meas hc
    hr₀_pos hr₀_lt (hγ_pos j) (hγ'_nn j) (hγγ'_lt j) hω₁_pos hω₁_mono hω₁_int hω₁_dini j
    (h_dom j) (h_bdry j) (h_diff j)
  refine ⟨∑ j : Fin m, C j, Finset.sum_nonneg fun j _ ↦ hC_nn j, fun j Z hZ ↦ ?_⟩
  obtain ⟨hci, hbd⟩ := hC j Z hZ
  refine ⟨hci, hbd.trans (div_le_div_of_nonneg_right (Finset.single_le_sum (fun k _ ↦ hC_nn k)
    (Finset.mem_univ j)) (Real.rpow_nonneg (mathcalR_nonneg X Z) _))⟩

/-- **Lemma 3** (`\label{IneqOmegMoDiffPract}`, `\eqref{EstIntCtNearCps}`): near each corner point
`X j`, for `Z ∈ closedDiskAt (ball 0 1) (r₀ / 2) (X j)`, the circle integral
`∮ S in C(0, 1), Ω S Z / (S - Z)` satisfies
`‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ (γ j)` for `γ j > 0`, `γ' j > 0`,
`γ j + γ' j < 1`, and a strict Dini integral condition on `ω₁`. -/
theorem exists_bound_circleIntegral_near_corner {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ γ' : Fin m → ℝ} (hγ_pos : ∀ j, 0 < γ j) (hγ'_pos : ∀ j, 0 < γ' j)
    (hγγ'_lt : ∀ j, γ j + γ' j < 1)
    {ω₁ : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁ η / η < C_d * ω₁ ε)
    (h_dom : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) r₀ (X j),
      ‖Ω S Z‖ ≤ c * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
        (mathcalR X S) ^ (γ j + γ' j)))
    (h_bdry : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ‖Ω S T‖ ≤ c * ((max (mathcalR X S) (mathcalR X T)) ^ (γ' j) /
        (mathcalR X S) ^ (γ j + γ' j)) * min (ω₁ ‖S - T‖ / ω₁ (mathcalR X T / 2)) 1)
    (h_diff : ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ c * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    ∃ C ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
      CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 ∧
        ‖∮ S in C(0, 1), Ω S Z / (S - Z)‖ ≤ C / (mathcalR X Z) ^ (γ j) :=
  exists_bound_circleIntegral_near_corner_general hm hX hΩ_meas hr₀_pos hr₀_lt hγ_pos
    (fun j ↦ (hγ'_pos j).le) hγγ'_lt hω₁_pos hω₁_mono hω₁_int
    (let ⟨C_d, hCd, h⟩ := hω₁_dini; ⟨C_d, hCd, fun ε hε ↦ (h ε hε).le⟩) h_dom h_bdry h_diff

end Lemma3

end Papers.arxiv_2504_17351
