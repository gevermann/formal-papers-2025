module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.CutoffBounds

public import Papers.arxiv_2503_11770.FixedAlphaCutoff

/-!
# High-Dimensional Cutoff Phenomenon for Fixed Exponent $m > 1$ and Non-Vacuity Witness

Formalization of Theorem `\label{th:fixed_exp}` and Section `\label{sec:initialdata}` (for fixed
$m > 1$ and polynomial initial ball radius $r\,d^\theta$) of Djalil Chafaï, Max Fathi, and
Nikita Simonov, *On the cutoff phenomenon for fast diffusion and porous medium equations*
(`arXiv:2503.11770`), together with a joint intended-domain non-vacuity witness at $d = 3$,
$\alpha = 1$, $m = 2/3$, proved under standard Lean axioms.
-/

@[expose] public section

public noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Main cutoff theorems for fixed exponent $m > 1$
(`\label{th:fixed_exp}` and Section `\label{sec:initialdata}`) -/

private lemma fixedExponent_exp_decay_bounds {m c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      let α := barenblattAlpha d m
      let u := Real.exp (-(c * Real.log (d : ℝ)) / α)
      0 < u ∧ u ≤ 1 / 2 ∧
      u ≤ (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)) ∧
      0 ≤ 1 - (1 - u) ^ α ∧ 1 - (1 - u) ^ α ≤ u ∧
      0 ≤ (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) ∧
      (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) ≤ 2 * u ∧
      0 ≤ 1 - (1 - u) ^ (2 * α) ∧ 1 - (1 - u) ^ (2 * α) ≤ 2 * u ∧
      0 ≤ (1 - u) ^ (2 * α - 2) ∧ (1 - u) ^ (2 * α - 2) ≤ 4 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hu_bound : ∀ d : ℕ, 2 ≤ d →
      Real.exp (-(c * Real.log (d : ℝ)) / barenblattAlpha d m) ≤
        (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)) := by
    intro d hd
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
    have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
    rw [barenblattAlpha_of_ne hden_pos.ne', one_div, div_inv_eq_mul,
      Real.rpow_def_of_pos hd_pos, Real.exp_le_exp]
    nlinarith
  have hsuper : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-c * (m - 1) * (d : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      ?_ ((tendsto_rpow_neg_atTop (by positivity : 0 < c * (m - 1))).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := hd_gt1.le
    rw [Function.comp_apply, Real.rpow_le_rpow_left_iff hd_gt1]
    nlinarith [mul_pos hc hm1]
  filter_upwards [eventually_ge_atTop 2,
    hsuper.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with d hd hsup_le
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
  have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
  set α := barenblattAlpha d m
  set u := Real.exp (-(c * Real.log (d : ℝ)) / α)
  have hα_eq : α = 1 / (2 - (d : ℝ) * (1 - m)) := barenblattAlpha_of_ne hden_pos.ne'
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_lt : α < 1 / 2 := by
    rw [hα_eq, div_lt_iff₀ hden_pos]
    nlinarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hu0 : 0 < u := Real.exp_pos _
  have hu_le_sup : u ≤ (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)) := hu_bound d hd
  have hu1 : u ≤ 1 / 2 := le_trans hu_le_sup hsup_le
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ge : 1 / 2 ≤ 1 - u := by linarith
  have hpow1 : (1 / 2 : ℝ) ^ (α - 1) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(α - 1) = 1 - α by ring]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - α ≤ 1)) (by rw [Real.rpow_one])
  have hpow2 : (1 / 2 : ℝ) ^ (2 * α - 2) ≤ 4 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(2 * α - 2) = 2 - 2 * α by ring]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 2 - 2 * α ≤ 2)) (by norm_num : (2 : ℝ) ^ (2 : ℝ) ≤ 4)
  have hpow3 : (1 / 2 : ℝ) ^ (2 * α - 1) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(2 * α - 1) = 1 - 2 * α by ring]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - 2 * α ≤ 1)) (by rw [Real.rpow_one])
  obtain ⟨hb1_low, hb1_up⟩ := one_sub_rpow_bounds hu0 hu1 hα_pos
  obtain ⟨hb2_low, hb2_up⟩ := one_sub_rpow_two_α_sub_one_bounds hu0 hu1 hα_pos h2α
  obtain ⟨hb3_low, hb3_up⟩ := one_sub_rpow_bounds hu0 hu1 (by positivity : 0 < 2 * α)
  refine ⟨hu0, hu1, hu_le_sup, ?_, ?_, hb2_low, ?_, ?_, ?_, Real.rpow_nonneg h1u_pos.le _, ?_⟩
  · exact le_trans (by positivity) hb1_low
  · have : α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) ≤ 1 := by
      have : max 1 ((1 / 2 : ℝ) ^ (α - 1)) ≤ 2 := max_le (by norm_num) hpow1
      nlinarith
    nlinarith
  · have : α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) ≤ 2 := by
      have : max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) ≤ 4 := max_le (by norm_num) hpow2
      nlinarith
    nlinarith
  · exact le_trans (by positivity) hb3_low
  · have : 2 * α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 1)) ≤ 2 := by
      have : max 1 ((1 / 2 : ℝ) ^ (2 * α - 1)) ≤ 2 := max_le (by norm_num) hpow3
      nlinarith
    nlinarith
  · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1u_ge (by linarith)) hpow2

private lemma tendsto_pmeFixedExp_superExp_zero {m c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)) * pmeFixedExpSecondMoment d m)
      atTop (𝓝 0) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm2_div := tendsto_pmeFixedExpSecondMoment_div_dim hm
  have hsuper2 : Tendsto (fun d : ℕ ↦ (d : ℝ) * (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_rpow_neg_atTop (by positivity : 0 < c * (m - 1))).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 / (c * (m - 1))) + 2)] with d hd
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
    have hd_ge : 2 / (c * (m - 1)) + 2 ≤ (d : ℝ) := by
      have : (Nat.ceil (2 / (c * (m - 1))) + 2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [Nat.le_ceil (2 / (c * (m - 1)))]
    have hprod : 2 ≤ c * (m - 1) * (d : ℝ) := by
      have : 2 / (c * (m - 1)) ≤ (d : ℝ) := by linarith
      rwa [div_le_iff₀' (by positivity)] at this
    rw [Function.comp_apply]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos, Real.rpow_le_rpow_left_iff hd_gt1]
    have hcm : 0 < c * (m - 1) := by positivity
    have h2cm : 2 * (c * (m - 1)) ≤ c * (m - 1) * (d : ℝ) := by nlinarith
    linarith [show 1 + -c * (m - 1) * (d : ℝ) = 1 - c * (m - 1) * (d : ℝ) by ring,
      show -(c * (m - 1)) = -c * (m - 1) by ring]
  simpa only [zero_mul] using (hsuper2.mul hm2_div).congr' (by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd0])

private lemma tendsto_pmeFixedExp_mass_superExp_zero {m c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)) * pmeFixedExpMassPow d m)
      atTop (𝓝 0) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hmm_lim := tendsto_pmeFixedExpMassPow hm
  have hsuper2 : Tendsto (fun d : ℕ ↦ (d : ℝ) * (d : ℝ) ^ (-c * (m - 1) * (d : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_rpow_neg_atTop (by positivity : 0 < c * (m - 1))).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 / (c * (m - 1))) + 2)] with d hd
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
    have hd_ge : 2 / (c * (m - 1)) + 2 ≤ (d : ℝ) := by
      have : (Nat.ceil (2 / (c * (m - 1))) + 2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [Nat.le_ceil (2 / (c * (m - 1)))]
    have hprod : 2 ≤ c * (m - 1) * (d : ℝ) := by
      have : 2 / (c * (m - 1)) ≤ (d : ℝ) := by linarith
      rwa [div_le_iff₀' (by positivity)] at this
    rw [Function.comp_apply]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos, Real.rpow_le_rpow_left_iff hd_gt1]
    have hcm : 0 < c * (m - 1) := by positivity
    have h2cm : 2 * (c * (m - 1)) ≤ c * (m - 1) * (d : ℝ) := by nlinarith
    linarith [show 1 + -c * (m - 1) * (d : ℝ) = 1 - c * (m - 1) * (d : ℝ) by ring,
      show -(c * (m - 1)) = -c * (m - 1) by ring]
  simpa only [zero_mul] using hsuper2.mul hmm_lim

private lemma fixedExponent_alpha_terms_zero {m c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    let α : ℕ → ℝ := fun d ↦ barenblattAlpha d m
    let t : ℕ → ℝ := fun d ↦ c * Real.log (d : ℝ)
    Tendsto (fun d : ℕ ↦ (fpScaleA (α d) (t d) - 1) ^ 2 * pmeFixedExpSecondMoment d m)
      atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ ↦
      (α d * (d : ℝ) / (2 * α d - 1)) * (1 - (fpScaleA (α d) (t d)) ^ ((2 * α d - 1) / α d)) *
          pmeFixedExpMassPow d m +
        (((fpScaleA (α d) (t d)) ^ 2 - 1) / 2) * pmeFixedExpSecondMoment d m)
      atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ ↦
      (fpScaleA (α d) (t d)) ^ 2 * (1 - (fpScaleA (α d) (t d)) ^ (-1 / α d)) ^ 2 *
        pmeFixedExpSecondMoment d m)
      atTop (𝓝 0) := by
  intro α t
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hdec := fixedExponent_exp_decay_bounds hm hc
  have hsup1 := tendsto_pmeFixedExp_superExp_zero hm hc
  have hsup2 := tendsto_pmeFixedExp_mass_superExp_zero hm hc
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero' ?_ ?_ hsup1
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 2, hdec] with d hd
        ⟨hu0, hu1, hu_sup, hb1_low, hb1_up, _, _, _, _, _, _⟩
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
      have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
      have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
      have hα_pos : 0 < α d := by
        dsimp only [α]; rw [barenblattAlpha_of_ne hden_pos.ne']; positivity
      have ha_eq : fpScaleA (α d) (t d) = (1 - Real.exp (-(c * Real.log (d : ℝ)) / α d)) ^ (α d) :=
        fpScaleA_of_ne hα_pos.ne' _
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      set u := Real.exp (-(c * Real.log (d : ℝ)) / α d)
      have hsq : (fpScaleA (α d) (t d) - 1) ^ 2 ≤ u := by
        rw [ha_eq, show ((1 - u) ^ (α d) - 1) ^ 2 = (1 - (1 - u) ^ (α d)) ^ 2 by ring]
        calc
          (1 - (1 - u) ^ (α d)) ^ 2 ≤ u ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hb1_low, abs_of_nonneg hu0.le]; exact hb1_up)
          _ ≤ u * 1 := by nlinarith
          _ = u := mul_one u
      exact mul_le_mul_of_nonneg_right (le_trans hsq hu_sup) hm2_nn
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsup1.neg) (by simpa using hsup2.const_mul 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hdec] with d hd
        ⟨hu0, hu1, hu_sup, _, _, hb2_low, _, hb3_low, hb3_up, _, _⟩
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
      have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
      have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
      have hα_pos : 0 < α d := by
        dsimp only [α]; rw [barenblattAlpha_of_ne hden_pos.ne']; positivity
      set u := Real.exp (-(c * Real.log (d : ℝ)) / α d)
      have h1u_pos : 0 < 1 - u := by linarith
      have ha_eq : fpScaleA (α d) (t d) = (1 - u) ^ (α d) :=
        fpScaleA_of_ne hα_pos.ne' _
      have ha_p1 : (fpScaleA (α d) (t d)) ^ ((2 * α d - 1) / α d) = (1 - u) ^ (2 * α d - 1) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α d * ((2 * α d - 1) / α d) = 2 * α d - 1 by field_simp [hα_pos.ne']]
      have ha_p2 : (fpScaleA (α d) (t d)) ^ 2 = (1 - u) ^ (2 * α d) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ (α d)) 2, ← Real.rpow_mul h1u_pos.le,
          Nat.cast_ofNat, show α d * 2 = 2 * α d by ring]
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      have hmm_nn : 0 ≤ pmeFixedExpMassPow d m := by
        rw [pmeFixedExpMassPow_def]; positivity
      rw [ha_p1, ha_p2]
      have hterm1 : 0 ≤ (α d * (d : ℝ) / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1)) *
          pmeFixedExpMassPow d m := by
        calc
          0 ≤ (d : ℝ) * ((α d / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1))) *
              pmeFixedExpMassPow d m := by positivity
          _ = (α d * (d : ℝ) / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1)) *
              pmeFixedExpMassPow d m := by ring
      have hu_sup' : u ≤ (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) := by
        simpa only [neg_mul] using hu_sup
      have hterm2 : -((d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpSecondMoment d m) ≤
          (((1 - u) ^ (2 * α d) - 1) / 2) * pmeFixedExpSecondMoment d m := by
        have h1 : -u ≤ ((1 - u) ^ (2 * α d) - 1) / 2 := by linarith
        calc
          -((d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpSecondMoment d m) =
              (-((d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))))) * pmeFixedExpSecondMoment d m := by ring
          _ ≤ (-u) * pmeFixedExpSecondMoment d m :=
              mul_le_mul_of_nonneg_right (neg_le_neg hu_sup') hm2_nn
          _ ≤ (((1 - u) ^ (2 * α d) - 1) / 2) * pmeFixedExpSecondMoment d m :=
              mul_le_mul_of_nonneg_right h1 hm2_nn
      linarith
    · filter_upwards [eventually_ge_atTop 2, hdec] with d hd
        ⟨hu0, hu1, hu_sup, _, _, _, hb2_up, hb3_low, _, _, _⟩
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
      have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
      have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
      have hα_pos : 0 < α d := by
        dsimp only [α]; rw [barenblattAlpha_of_ne hden_pos.ne']; positivity
      set u := Real.exp (-(c * Real.log (d : ℝ)) / α d)
      have h1u_pos : 0 < 1 - u := by linarith
      have ha_eq : fpScaleA (α d) (t d) = (1 - u) ^ (α d) :=
        fpScaleA_of_ne hα_pos.ne' _
      have ha_p1 : (fpScaleA (α d) (t d)) ^ ((2 * α d - 1) / α d) = (1 - u) ^ (2 * α d - 1) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α d * ((2 * α d - 1) / α d) = 2 * α d - 1 by field_simp [hα_pos.ne']]
      have ha_p2 : (fpScaleA (α d) (t d)) ^ 2 = (1 - u) ^ (2 * α d) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ (α d)) 2, ← Real.rpow_mul h1u_pos.le,
          Nat.cast_ofNat, show α d * 2 = 2 * α d by ring]
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      have hmm_nn : 0 ≤ pmeFixedExpMassPow d m := by
        rw [pmeFixedExpMassPow_def]; positivity
      rw [ha_p1, ha_p2]
      have hu_sup' : u ≤ (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) := by
        simpa only [neg_mul] using hu_sup
      have hterm1 : (α d * (d : ℝ) / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1)) *
          pmeFixedExpMassPow d m ≤
          2 * ((d : ℝ) * (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpMassPow d m) := by
        calc
          (α d * (d : ℝ) / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1)) *
              pmeFixedExpMassPow d m =
            (d : ℝ) * ((α d / (2 * α d - 1)) * (1 - (1 - u) ^ (2 * α d - 1))) *
              pmeFixedExpMassPow d m := by ring
          _ ≤ (d : ℝ) * (2 * u) * pmeFixedExpMassPow d m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb2_up (Nat.cast_nonneg d)) hmm_nn
          _ ≤ (d : ℝ) * (2 * (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ)))) * pmeFixedExpMassPow d m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)) hmm_nn
          _ = 2 * ((d : ℝ) * (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpMassPow d m) := by
              ring
      have hterm2 : (((1 - u) ^ (2 * α d) - 1) / 2) * pmeFixedExpSecondMoment d m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hm2_nn
      linarith
  · refine squeeze_zero' ?_ ?_ (by simpa using hsup1.const_mul 4)
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 2, hdec] with d hd
        ⟨hu0, hu1, hu_sup, _, _, _, _, _, _, hpow_nn, hpow_up⟩
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
      have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
      have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
      have hα_pos : 0 < α d := by
        dsimp only [α]; rw [barenblattAlpha_of_ne hden_pos.ne']; positivity
      set u := Real.exp (-(c * Real.log (d : ℝ)) / α d)
      have h1u_pos : 0 < 1 - u := by linarith
      have ha_eq : fpScaleA (α d) (t d) = (1 - u) ^ (α d) :=
        fpScaleA_of_ne hα_pos.ne' _
      have ha_neg : (fpScaleA (α d) (t d)) ^ (-1 / α d) = (1 - u) ^ (-1 : ℝ) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α d * (-1 / α d) = -1 by field_simp [hα_pos.ne']]
      have ha_p2 : (fpScaleA (α d) (t d)) ^ 2 = (1 - u) ^ (2 * α d) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ (α d)) 2, ← Real.rpow_mul h1u_pos.le,
          Nat.cast_ofNat, show α d * 2 = 2 * α d by ring]
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      rw [ha_p2, ha_neg, Real.rpow_neg_one]
      have hfactor : (1 - u) ^ (2 * α d) * (1 - (1 - u)⁻¹) ^ 2 =
          (1 - u) ^ (2 * α d - 2) * u ^ 2 := by
        have hsub : 1 - (1 - u)⁻¹ = -u * (1 - u)⁻¹ := by field_simp [h1u_pos.ne']; ring
        have hp : (1 - u) ^ (2 * α d) = (1 - u) ^ (2 * α d - 2) * (1 - u) ^ (2 : ℝ) := by
          rw [← Real.rpow_add h1u_pos]; congr 1; ring
        rw [hsub, hp, Real.rpow_two]
        field_simp [h1u_pos.ne']
      rw [hfactor]
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have hu_sup' : u ≤ (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) := by
        simpa only [neg_mul] using hu_sup
      calc
        (1 - u) ^ (2 * α d - 2) * u ^ 2 * pmeFixedExpSecondMoment d m ≤
            4 * (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpSecondMoment d m := by
          have h1 : (1 - u) ^ (2 * α d - 2) * u ^ 2 ≤
              4 * (d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) := by
            have h2 : (1 - u) ^ (2 * α d - 2) * u ^ 2 ≤ 4 * u := by nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right h1 hm2_nn
        _ = 4 * ((d : ℝ) ^ (-(c * (m - 1) * (d : ℝ))) * pmeFixedExpSecondMoment d m) := by ring

/-- High-dimensional cutoff phenomenon for fixed exponent $m > 1$ with initial ball radius
$r\,d^\theta$ ($\theta > 0$) and critical time $t_d = \theta\log d$
(Section `\label{sec:initialdata}`, line 286). -/
theorem cutoff_generalRadiusExponent_fixedExponent {m r θ : ℝ}
    (hm : 1 < m) (hr : 0 < r) (hθ : 0 < θ) :
    let C : ℕ → ℝ := fun d ↦ barenblattNormalizedC d m
    let R : ℕ → ℝ := fun d ↦ r * (d : ℝ) ^ θ
    let tCrit : ℕ → ℝ := fun d ↦ θ * Real.log (d : ℝ)
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d m (C d))
          (fpSolutionMeasure d m (C d) ((1 - ε) * tCrit d) x₀)}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 - ε) * tCrit d) x₀)
          (fpEquilibrium d m (C d))}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 - ε) * tCrit d) x₀)})
        atTop atTop) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d m (C d))
          (fpSolutionMeasure d m (C d) ((1 + ε) * tCrit d) x₀)}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 + ε) * tCrit d) x₀)
          (fpEquilibrium d m (C d))}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 + ε) * tCrit d) x₀)})
        atTop (𝓝 0)) := by
  intro C R tCrit
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  refine ⟨?_, ?_⟩
  · intro ε hε0 hε1
    set c := (1 - ε) * θ
    have hc : 0 < c := mul_pos (sub_pos.mpr hε1) hθ
    have hc_lt : c < θ := by dsimp only [c]; nlinarith
    have ht_eq : ∀ d : ℕ, (1 - ε) * tCrit d = c * Real.log (d : ℝ) := fun d ↦ by
      dsimp only [c, tCrit]; ring
    obtain ⟨_, hH_lim, _⟩ := fixedExponent_alpha_terms_zero hm hc
    have hr1 : Tendsto (fun d : ℕ ↦ (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
        atTop atTop := tendsto_radius_decay_atTop hr hc_lt
    have hr2 : Tendsto (fun d : ℕ ↦ (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2)
        atTop atTop :=
      (hr1.atTop_div_const two_pos).congr fun d ↦ by ring
    refine ⟨tendsto_atTop_mono' atTop ?_ hr1,
      tendsto_atTop_mono' atTop ?_ (hr2.atTop_add hH_lim),
      tendsto_atTop_mono' atTop ?_ hr1⟩
    · filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_wassersteinSq_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos (by positivity),
        ht_eq]
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      have hpos : 0 ≤ (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ)) - 1) ^ 2 *
          pmeFixedExpSecondMoment d m := by positivity
      linarith
    · filter_upwards [eventually_ge_atTop 2] with d hd
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_tsallisRelEntropy_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos
        (by positivity), ht_eq]
      linarith
    · filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_relFisherInfo_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos (by positivity),
        ht_eq]
      have hm2_nn : 0 ≤ pmeFixedExpSecondMoment d m := by
        rw [pmeFixedExpSecondMoment_def]; positivity
      have hpos : 0 ≤ (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^ 2 *
          (1 - (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^
            (-1 / barenblattAlpha d m)) ^ 2 *
          pmeFixedExpSecondMoment d m := by positivity
      linarith
  · intro ε hε
    set c := (1 + ε) * θ
    have hc : 0 < c := mul_pos (by linarith) hθ
    have hc_gt : θ < c := by dsimp only [c]; nlinarith
    have ht_eq : ∀ d : ℕ, (1 + ε) * tCrit d = c * Real.log (d : ℝ) := fun d ↦ by
      dsimp only [c, tCrit]; ring
    obtain ⟨hW_lim, hH_lim, hI_lim⟩ := fixedExponent_alpha_terms_zero hm hc
    have hr1 : Tendsto (fun d : ℕ ↦ (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
        atTop (𝓝 0) := tendsto_radius_decay_zero hc_gt
    have hr2 : Tendsto (fun d : ℕ ↦ (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2)
        atTop (𝓝 0) := by
      simpa only [zero_div] using (hr1.div_const 2).congr fun d ↦ by ring
    refine ⟨?_, ?_, ?_⟩
    · refine (by simpa using hW_lim.add hr1 : Tendsto (fun d : ℕ ↦
          (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ)) - 1) ^ 2 *
            pmeFixedExpSecondMoment d m +
          (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ)))) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have ht_pos : 0 < (1 + ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_wassersteinSq_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos (by positivity),
        ht_eq]
    · refine (by simpa using hH_lim.add hr2 : Tendsto (fun d : ℕ ↦
          ((barenblattAlpha d m * (d : ℝ) / (2 * barenblattAlpha d m - 1)) *
            (1 - (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^
              ((2 * barenblattAlpha d m - 1) / barenblattAlpha d m)) *
            pmeFixedExpMassPow d m +
          (((fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^ 2 - 1) / 2) *
            pmeFixedExpSecondMoment d m) +
          (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have ht_pos : 0 < (1 + ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_tsallisRelEntropy_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos
        (by positivity), ht_eq]
    · refine (by simpa using hr1.add hI_lim : Tendsto (fun d : ℕ ↦
          (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))) +
          (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^ 2 *
            (1 - (fpScaleA (barenblattAlpha d m) (c * Real.log (d : ℝ))) ^
              (-1 / barenblattAlpha d m)) ^ 2 *
            pmeFixedExpSecondMoment d m) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have ht_pos : 0 < (1 + ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_relFisherInfo_fpSolution_fixedExponent (d := d) (by omega) hm ht_pos (by positivity),
        ht_eq]

/-- Main cutoff theorem for fixed exponent (`\label{th:fixed_exp}`, Theorem 1.2): for fixed
$m > 1$, $r > 0$, and $\alpha = \frac{1}{2 - d(1 - m)}$, the Fokker–Planck evolution started at
$x_0$ with $\|x_0\| \le r\sqrt{d}$ exhibits a cutoff at $t_d = \frac{1}{2}\log d$ with respect to
$W_2^2$, $\mathrm{H}_m$, and $\mathrm{I}_m$. -/
theorem cutoff_fixedExponent {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    let C : ℕ → ℝ := fun d ↦ barenblattNormalizedC d m
    let R : ℕ → ℝ := fun d ↦ r * Real.sqrt (d : ℝ)
    let tCrit : ℕ → ℝ := fun d ↦ (1 / 2 : ℝ) * Real.log (d : ℝ)
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d m (C d))
          (fpSolutionMeasure d m (C d) ((1 - ε) * tCrit d) x₀)}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 - ε) * tCrit d) x₀)
          (fpEquilibrium d m (C d))}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 - ε) * tCrit d) x₀)})
        atTop atTop) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d m (C d))
          (fpSolutionMeasure d m (C d) ((1 + ε) * tCrit d) x₀)}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 + ε) * tCrit d) x₀)
          (fpEquilibrium d m (C d))}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d m
          (fpSolution d m (fpSolutionConst d m (C d)) ((1 + ε) * tCrit d) x₀)})
        atTop (𝓝 0)) := by
  have hgen := cutoff_generalRadiusExponent_fixedExponent hm hr (by norm_num : (0 : ℝ) < 1 / 2)
  have hR : ∀ d : ℕ, r * (d : ℝ) ^ (1 / 2 : ℝ) = r * Real.sqrt (d : ℝ) := fun d ↦ by
    rw [Real.sqrt_eq_rpow]
  simpa only [hR] using hgen

/-! ### Joint intended-domain non-vacuity witness -/

/-- Non-vacuity witness on a genuine intended-domain instance ($d = 3$, $\alpha = 1$,
$m = \frac{d - 1}{d} = 2/3 \in (1/3, 1)$, $t = 1$, $x_0 = e_1$): the stationary Barenblatt
distribution has unit mass, and all three divergences $W_2^2$, $\mathrm{H}_m$, and $\mathrm{I}_m$
along `fpSolution` are strictly positive. -/
theorem cutoff_witness_d3_alpha1 :
    let d : ℕ := 3
    let α : ℝ := 1
    let m : ℝ := barenblattExponentOfAlpha d α
    let C : ℝ := barenblattNormalizedC d m
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    m = 2 / 3 ∧
      ∫ x, fpEquilibrium d m C x = 1 ∧
      0 < wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C 1 x₀) ∧
      0 < tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) 1 x₀)
        (fpEquilibrium d m C) ∧
      0 < relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) 1 x₀) := by
  intro d α m C x₀
  have hm_val : m = 2 / 3 := by
    dsimp only [m, d, α]
    rw [barenblattExponentOfAlpha_of_ne (by omega) one_ne_zero]
    norm_num
  obtain ⟨hm_pos, hm1, hα_back, hden, hint, hmass, hint2, hm2_eq, hintm, hmm_eq⟩ :=
    fixedAlpha_equilibrium_data (d := 3) (α := 1) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num)
  have hα' : 0 < barenblattAlpha d m := by rw [hα_back]; exact zero_lt_one
  have h2α : 2 * barenblattAlpha d m - 1 ≠ 0 := by
    rw [hα_back]; norm_num
  have hx₀ : ‖x₀‖ ^ 2 = 1 := by
    dsimp only [x₀]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one, one_pow]
  have hm2_pos : 0 < ∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y := by
    rw [hm2_eq]
    exact fixedAlphaSecondMoment_pos (d := 3) (α := 1) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num)
  have hmm_pos : 0 < ∫ y, (fpEquilibrium d m C y) ^ m := by
    rw [hmm_eq]
    exact fixedAlphaMassPow_pos (d := 3) (α := 1) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num)
  refine ⟨hm_val, hmass, ?_, ?_, ?_⟩
  · have hw := wassersteinSq_fpSolution (C := C) zero_lt_one hm_pos.ne' hm1 hα' hden
      hint hmass hint2 x₀
    dsimp only at hw
    rw [hw, hα_back, hx₀]
    positivity
  · have hh := tsallisRelEntropy_fpSolution (C := C) zero_lt_one hm_pos hm1 hα' hden h2α
      hint hmass hint2 hintm x₀
    dsimp only at hh
    rw [hh, hα_back, hx₀]
    have ha_eq : fpScaleA 1 1 = 1 - Real.exp (-1) := by
      rw [fpScaleA_of_ne one_ne_zero]
      norm_num
    have hu0 : 0 < Real.exp (-1) := Real.exp_pos _
    have hu1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg 1]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2e
        _ = 1 / 2 := by norm_num
    have hg := entropy_cancellation_lower hu0 hu1 zero_lt_one (by norm_num)
    have hge : 0 ≤ 1 / (2 * (1 : ℝ) - 1) * (1 - (1 - Real.exp (-1)) ^ (2 * (1 : ℝ) - 1)) +
        ((1 - Real.exp (-1)) ^ (2 * (1 : ℝ)) - 1) / 2 := le_trans (by positivity) hg
    rw [ha_eq]
    dsimp only [d]
    push_cast
    have hsplit : ((1 * 3 / (2 * 1 - 1) * (1 - (1 - Real.exp (-1)) ^ ((2 * 1 - 1) / (1 : ℝ))) *
          ∫ y, fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y ^
            barenblattExponentOfAlpha 3 1) +
        ((1 - Real.exp (-1)) ^ 2 - 1) / 2 *
          ∫ y, ‖y‖ ^ 2 * fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y) +
        Real.exp (-2 * 1) * 1 / 2 =
        3 * (∫ y, fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y ^
            barenblattExponentOfAlpha 3 1) *
          (1 / (2 * (1 : ℝ) - 1) * (1 - (1 - Real.exp (-1)) ^ (2 * (1 : ℝ) - 1)) +
            ((1 - Real.exp (-1)) ^ (2 * (1 : ℝ)) - 1) / 2) +
        ((1 - Real.exp (-1)) ^ 2 - 1) / 2 *
          ((∫ y, ‖y‖ ^ 2 * fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y) -
            3 * ∫ y, fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y ^
              barenblattExponentOfAlpha 3 1) +
        Real.exp (-2 * 1) * 1 / 2 := by
      norm_num [Real.rpow_one]; ring
    have heq_m2 : ∫ y, ‖y‖ ^ 2 * fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y =
        3 * ∫ y, fpEquilibrium 3 (barenblattExponentOfAlpha 3 1) C y ^
          barenblattExponentOfAlpha 3 1 := by
      rw [hm2_eq, hmm_eq, fixedAlphaSecondMoment_of_gt 3 (by norm_num),
        fixedAlphaMassPow_of_gt 3 (by norm_num),
        fdeSecondMomentFormula_def, fdeMassPowFormula_def]
      norm_num [Real.rpow_one]; ring
    rw [hsplit, heq_m2, sub_self, mul_zero, add_zero]
    positivity
  · have hi := relFisherInfo_fpSolution (C := C) zero_lt_one hm_pos hm1 hα' hden
      hint hmass hint2 x₀
    dsimp only at hi
    rw [hi, hα_back, hx₀]
    positivity

end Papers.arxiv_2503_11770
end
