module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22401.InfiniteHorizonLinear
public import Papers.arxiv_2506_22401.InfiniteHorizonLoss

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Infinite-Horizon Linear-MDP VAC Regret Bound, Sample Complexity, and Counterexample

This module proves the infinite-horizon Value-Incentivized Actor-Critic (VAC) regret bound,
its verbatim unshifted-logarithm corollary, iteration and sample complexity corollaries, and the
Errata 4 unshifted-logarithm counterexample on `Unit × Bool` from `arXiv:2506.22401v1` under
standard Lean axioms.

## Source correspondence

- `onlineRL_infinite.tex` §4 (`thm:Q_opt_regret_infinite`, `eq:alpha`, `eq:regret_infinite`,
  lines 129–145) and `appendix_proof_RL_infinite.tex` (`sec_app:proof_Q_opt_infinite`,
  lines 43–118): cumulative regret bound (`discounted_linear_vac_regret_bound`), unshifted
  logarithm corollary (`discounted_linear_vac_regret_bound_of_exp_le`), minimum-suboptimality
  and sample-complexity bounds (`discounted_linear_vac_min_suboptimality`,
  `discounted_linear_vac_sample_complexity`, `exists_discounted_vac_polylog_horizon`), and
  unshifted-log boundary counterexample (`exists_discounted_linear_unshifted_log_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2506_22401

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Infinite-Horizon Linear-MDP VAC Regret Bounds -/

section LinearRegret

private theorem integrable_of_meas_bdd_regret {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private theorem small_T_triv_le_two_R {d T : ℕ} {γ L_eff : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hL1 : 1 ≤ L_eff)
    (hsmall : (T : ℝ) ≤ (d : ℝ) ^ 2 / (1 - γ) ^ 2) :
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2))
    (T : ℝ) / (1 - γ) ≤
      2 * ((d : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) ^ 2 * Real.sqrt (L_eff * I_log)) := by
  intro I_log
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1m_le : 1 - γ ≤ 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsqrtT1 : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr hT1
  have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt (T : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hI_pos : 0 < I_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hL_pos : 0 < L_eff := by linarith
  let R : ℝ := (d : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) ^ 2 * Real.sqrt (L_eff * I_log)
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hR_sq : R ^ 2 = (d : ℝ) ^ 2 * (T : ℝ) * (L_eff * I_log) / (1 - γ) ^ 4 := by
    dsimp only [R]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hT_pos.le,
      Real.sq_sqrt (mul_nonneg hL_pos.le hI_pos.le)]
    ring
  let x : ℝ := (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_log : x / (1 + x) ≤ I_log := by
    have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    simpa only [hid] using Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + x)
  by_cases hx1 : x ≤ 1
  · have hx_half : x / 2 ≤ L_eff * I_log :=
      ((div_le_div_of_nonneg_left hx_pos.le (by positivity) (by linarith)).trans hx_log).trans
        (le_mul_of_one_le_left hI_pos.le hL1)
    have hmul := mul_le_mul_of_nonneg_left hx_half (by positivity :
      0 ≤ (d : ℝ) ^ 2 * (T : ℝ) / (1 - γ) ^ 4)
    have hlhs_eq : (d : ℝ) ^ 2 * (T : ℝ) / (1 - γ) ^ 4 * (x / 2) =
        (d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) / (2 * (1 - γ) ^ 6) := by
      dsimp only [x]; rw [hT32]; field_simp
    have hrhs_eq : (d : ℝ) ^ 2 * (T : ℝ) / (1 - γ) ^ 4 * (L_eff * I_log) = R ^ 2 := by
      rw [hR_sq]; ring
    rw [hlhs_eq, hrhs_eq] at hmul
    have hsq_le : ((T : ℝ) / (1 - γ)) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [div_pow]
      have hnum : (T : ℝ) ^ 2 ≤ (d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
        have h1d : 1 ≤ (d : ℝ) * Real.sqrt (T : ℝ) := one_le_mul_of_one_le_of_one_le hd1 hsqrtT1
        nlinarith only [h1d, sq_nonneg (T : ℝ)]
      have hden : (1 - γ) ^ 6 ≤ (1 - γ) ^ 2 := by
        rw [show (1 - γ) ^ 6 = (1 - γ) ^ 2 * (1 - γ) ^ 4 by ring]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h1m.le h1m_le)
      have hdiv : (T : ℝ) ^ 2 / (1 - γ) ^ 2 ≤
          (d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) / (1 - γ) ^ 6 :=
        div_le_div₀ (by positivity) hnum (pow_pos h1m 6) hden
      have htwice : (d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) / (1 - γ) ^ 6 =
          2 * ((d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) / (2 * (1 - γ) ^ 6)) := by
        field_simp [h1m.ne']
      have h2R : 2 * ((d : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (T : ℝ) / (2 * (1 - γ) ^ 6)) ≤
          2 * R ^ 2 := mul_le_mul_of_nonneg_left hmul zero_le_two
      nlinarith only [hdiv, htwice, h2R, sq_nonneg R]
    nlinarith only [hsq_le, div_nonneg hT_pos.le h1m.le, hR_nn]
  · have hx_gt : 1 < x := lt_of_not_ge hx1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hI_half : 1 / 2 ≤ L_eff * I_log :=
      (hlog2_ge.trans (Real.log_le_log zero_lt_two (by linarith))).trans
        (le_mul_of_one_le_left hI_pos.le hL1)
    have hsqrt_half : 1 ≤ 2 * Real.sqrt (L_eff * I_log) := by
      linarith [Real.le_sqrt_of_sq_le (by linarith : (1 / 2 : ℝ) ^ 2 ≤ L_eff * I_log)]
    have hsqrtT_le : Real.sqrt (T : ℝ) ≤ (d : ℝ) / (1 - γ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨div_nonneg hd_pos.le h1m.le, by simpa [div_pow] using hsmall⟩
    calc (T : ℝ) / (1 - γ)
        = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) := by rw [Real.mul_self_sqrt hT_pos.le]
      _ ≤ ((d : ℝ) / (1 - γ)) * Real.sqrt (T : ℝ) / (1 - γ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrtT_le (Real.sqrt_nonneg _)) h1m.le
      _ = (d : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) ^ 2 := by field_simp
      _ ≤ (d : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) ^ 2 * (2 * Real.sqrt (L_eff * I_log)) :=
          le_mul_of_one_le_right (by positivity) hsqrt_half
      _ = 2 * R := by dsimp only [R]; ring

private theorem large_T_covering_le {A : Type*} [Fintype A] [Nontrivial A]
    {d T : ℕ} {γ δ : ℝ} (hd : 0 < d) (hT : 0 < T) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlarge : (d : ℝ) ^ 2 / (1 - γ) ^ 2 < (T : ℝ)) :
    let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) * (1 - γ) / (d : ℝ)
    let L_shift : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    (d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - γ)) +
      (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - γ)) +
      Real.log (Real.exp 1 + 1 / δ) +
      (1 - γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤
      14 * (d : ℝ) * L_shift := by
  intro B L_shift
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hcardA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogA_ge : (1 / 2 : ℝ) ≤ Real.log (Fintype.card A) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hlog2.trans (Real.log_le_log (by norm_num) hcardA)
  have hlogA_pos : 0 < Real.log (Fintype.card A) := by linarith
  let X : ℝ := Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ
  have he2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlogT_pos : 0 < Real.log (Fintype.card A) * (T : ℝ) / δ := by positivity
  have hX2 : (2 : ℝ) < X := by dsimp only [X]; linarith
  have hL1 : 1 ≤ L_shift :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hTlogA_le_X : (T : ℝ) * Real.log (Fintype.card A) ≤ X := by
    have h1 : (T : ℝ) * Real.log (Fintype.card A) ≤ Real.log (Fintype.card A) * (T : ℝ) / δ := by
      rw [mul_comm (T : ℝ), le_div_iff₀ hδ0]
      exact mul_le_of_le_one_right (by positivity) hδ1.le
    dsimp only [X]; linarith [Real.exp_pos 1]
  have hT_le_2X : (T : ℝ) ≤ 2 * X := by nlinarith only [hTlogA_le_X, hlogA_ge, hT_pos]
  have hsq_d : Real.sqrt d ≤ (d : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg d, by nlinarith only [hd1]⟩
  have h1_le_X2 : 1 ≤ X ^ 2 := by nlinarith only [hX2]
  have hc1 : Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - γ)) ≤ 6 * L_shift := by
    have hsqrtT_gt : (d : ℝ) / (1 - γ) < Real.sqrt (T : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg hd_pos.le h1m.le)]; simpa [div_pow] using hlarge
    have hsqrtT_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hT_pos.le, by nlinarith only [hT1]⟩
    have hfac : Real.sqrt d / (1 - γ) ≤ (T : ℝ) :=
      ((div_le_div_of_nonneg_right hsq_d h1m.le).trans hsqrtT_gt.le).trans hsqrtT_le
    have hT2 : (T : ℝ) ^ 2 ≤ 4 * X ^ 2 := by nlinarith only [hT_le_2X, hT_pos, hX2]
    have hterm1 : 2 * Real.sqrt d * (T : ℝ) / (1 - γ) ≤ 8 * X ^ 2 := by
      have hmul : 2 * (Real.sqrt d / (1 - γ)) * (T : ℝ) ≤ 2 * (T : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac zero_le_two) hT_pos.le
        linarith only [h]
      have hid : 2 * Real.sqrt d * (T : ℝ) / (1 - γ) = 2 * (Real.sqrt d / (1 - γ)) * (T : ℝ) := by
        ring
      nlinarith only [hid, hmul, hT2]
    have h16_le_X4 : (16 : ℝ) ≤ X ^ 4 := by
      simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num) hX2.le 4
    have harg_le : 1 + 2 * Real.sqrt d * (T : ℝ) / (1 - γ) ≤ X ^ 6 := by
      have h16 : 16 * X ^ 2 ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_right h16_le_X4 (sq_nonneg X)
      nlinarith only [h1_le_X2, hterm1, h16, sq_nonneg X]
    refine (Real.log_le_log (by positivity) harg_le).trans ?_
    rw [Real.log_pow]; norm_num; linarith
  have hc2 : Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - γ)) ≤ 5 * L_shift := by
    have hdiv_d : Real.sqrt d / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hsq_d
    have hid : 2 * B * Real.sqrt d * (T : ℝ) / (1 - γ) =
        2 * (T : ℝ) * ((T : ℝ) * Real.log (Fintype.card A)) * (Real.sqrt d / (d : ℝ)) := by
      dsimp only [B]; field_simp [h1m.ne', hd_pos.ne']
    have hterm2 : 2 * B * Real.sqrt d * (T : ℝ) / (1 - γ) ≤ 4 * X ^ 2 := by
      rw [hid]
      have h1 := mul_le_mul_of_nonneg_left hdiv_d
        (by positivity : 0 ≤ 2 * (T : ℝ) * ((T : ℝ) * Real.log (Fintype.card A)))
      have h2 := mul_le_mul (by linarith : 2 * (T : ℝ) ≤ 2 * (2 * X)) hTlogA_le_X
        (by positivity) (by positivity)
      linarith only [h1, h2]
    have h8_le_X3 : (8 : ℝ) ≤ X ^ 3 := by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) hX2.le 3
    have harg_le : 1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - γ) ≤ X ^ 5 := by
      have h8 : 8 * X ^ 2 ≤ X ^ 3 * X ^ 2 := mul_le_mul_of_nonneg_right h8_le_X3 (sq_nonneg X)
      nlinarith only [h1_le_X2, hterm2, h8, sq_nonneg X]
    refine (Real.log_le_log (by positivity) harg_le).trans ?_
    rw [Real.log_pow]; norm_num; linarith
  have hc3 : Real.log (Real.exp 1 + 1 / δ) ≤ 2 * (d : ℝ) * L_shift := by
    have hinv : 1 / δ ≤ 2 * (Real.log (Fintype.card A) * (T : ℝ) / δ) := by
      have h12 : 1 ≤ 2 * (Real.log (Fintype.card A) * (T : ℝ)) := by nlinarith only [hlogA_ge, hT1]
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right h12 hδ0.le
    have harg_le : Real.exp 1 + 1 / δ ≤ X ^ 2 := by
      have h2X : Real.exp 1 + 1 / δ ≤ 2 * X := by dsimp only [X]; linarith [Real.exp_pos 1]
      nlinarith only [h2X, hX2]
    have hlog2 : Real.log (Real.exp 1 + 1 / δ) ≤ 2 * L_shift := by
      refine (Real.log_le_log (by positivity) harg_le).trans ?_
      rw [Real.log_pow]; norm_num; rfl
    exact hlog2.trans (by nlinarith only [hd1, hL1])
  have hc4 : (1 - γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤ (d : ℝ) * L_shift := by
    have heq : (1 - γ) * (T : ℝ) * Real.log (Fintype.card A) / B = (d : ℝ) := by
      dsimp only [B]; field_simp [h1m.ne', hT_pos.ne', hlogA_pos.ne']
    rw [heq]; exact le_mul_of_one_le_right hd_pos.le hL1
  nlinarith only [mul_le_mul_of_nonneg_left hc1 hd_pos.le,
    mul_le_mul_of_nonneg_left hc2 hd_pos.le, hc3, hc4]

private theorem large_T_value_terms_le {d T : ℕ} {γ L_eff : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hL1 : 1 ≤ L_eff)
    (hlarge : (d : ℝ) ^ 2 / (1 - γ) ^ 2 < (T : ℝ)) :
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2))
    let R : ℝ := (d : ℝ) * Real.sqrt (T : ℝ) / (1 - γ) ^ 2 * Real.sqrt (L_eff * I_log)
    (7 / (1 - γ)) * ((d : ℝ) * I_log) ≤ 14 * R ∧
      3 * (T : ℝ) * (d : ℝ) * (1 / Real.sqrt (T : ℝ)) / (2 * (1 - γ)) ≤ 3 * R ∧
      (d : ℝ) / (1 - γ) ≤ 2 * R := by
  intro I_log R
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1m_le : 1 - γ ≤ 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsqrtT1 : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr hT1
  have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt (T : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hI_pos : 0 < I_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hL_pos : 0 < L_eff := by linarith
  have hR_sq : R ^ 2 = (d : ℝ) ^ 2 * (T : ℝ) * (L_eff * I_log) / (1 - γ) ^ 4 := by
    dsimp only [R]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hT_pos.le,
      Real.sq_sqrt (mul_nonneg hL_pos.le hI_pos.le)]
    ring
  have h1m2_le : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ h1m.le h1m_le
  have h_7 : (7 / (1 - γ)) * ((d : ℝ) * I_log) ≤ 14 * R := by
    have hI_le : I_log ≤ Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ)) + 2 * Real.log (1 / (1 - γ)) := by
      have harg : 1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2) ≤
          (1 + (T : ℝ) ^ (3 / 2 : ℝ)) * (1 / (1 - γ)) ^ 2 := by
        have h1u : (1 : ℝ) ≤ (1 / (1 - γ)) ^ 2 := by
          rw [one_div, inv_pow, one_le_inv₀ (pow_pos h1m 2)]; exact h1m2_le
        have h2 : (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2) ≤
            (T : ℝ) ^ (3 / 2 : ℝ) * (1 / (1 - γ)) ^ 2 := by
          calc (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)
              = ((T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) / (1 - γ) ^ 2 := (div_div _ _ _).symm
            _ ≤ (T : ℝ) ^ (3 / 2 : ℝ) / (1 - γ) ^ 2 :=
                div_le_div_of_nonneg_right (div_le_self (by positivity) hd1) (sq_nonneg _)
            _ = (T : ℝ) ^ (3 / 2 : ℝ) * (1 / (1 - γ)) ^ 2 := by
                rw [one_div, inv_pow, div_eq_mul_inv]
        linarith
      refine (Real.log_le_log (by positivity) harg).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hlogT32 : Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 * (T : ℝ) - 1 := by
      have hsqrtT_le_T : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨hT_pos.le, by nlinarith only [hT1]⟩
      have h1T : 1 + (T : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (T : ℝ) ^ 2 := by
        rw [hT32]; nlinarith only [hT1, hsqrtT_le_T]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
      have hlogT : Real.log (T : ℝ) ≤ (T : ℝ) - 1 := Real.log_le_sub_one_of_pos hT_pos
      calc Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ))
          ≤ Real.log (2 * (T : ℝ) ^ 2) := Real.log_le_log (by positivity) h1T
        _ = Real.log 2 + 2 * Real.log (T : ℝ) := by
            rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hT_pos.ne'), Real.log_pow]; ring
        _ ≤ 2 * (T : ℝ) - 1 := by linarith only [hlog2, hlogT]
    have hu2_I : (1 - γ) ^ 2 * I_log ≤ 4 * (T : ℝ) := by
      have h2u : 2 * (1 - γ) ^ 2 * Real.log (1 / (1 - γ)) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr h1m))
          (by positivity : 0 ≤ 2 * (1 - γ) ^ 2)
        have h2 : 2 * (1 - γ) ^ 2 * (1 / (1 - γ) - 1) = 2 * (1 - γ) * (1 - (1 - γ)) := by
          field_simp [h1m.ne']
        nlinarith only [h1, h2, sq_nonneg (2 * (1 - γ) - 1)]
      have hfirst : (1 - γ) ^ 2 * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 * (T : ℝ) - 1 :=
        (mul_le_of_le_one_left (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
          h1m2_le).trans hlogT32
      have hmul := mul_le_mul_of_nonneg_left hI_le (sq_nonneg (1 - γ))
      linarith only [hmul, hfirst, h2u, hT1]
    have h4T : (1 - γ) ^ 2 * I_log ≤ 4 * (T : ℝ) * L_eff :=
      hu2_I.trans (le_mul_of_one_le_right (by positivity) hL1)
    have hmul_d := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4T hI_pos.le) (pow_nonneg h1m.le 4))
      (by positivity : 0 ≤ 49 * (d : ℝ) ^ 2)
    have hlhs : 49 * (d : ℝ) ^ 2 * ((1 - γ) ^ 2 * I_log * I_log / (1 - γ) ^ 4) =
        ((7 / (1 - γ)) * ((d : ℝ) * I_log)) ^ 2 := by field_simp [h1m.ne']; ring
    have hrhs : 49 * (d : ℝ) ^ 2 * (4 * (T : ℝ) * L_eff * I_log / (1 - γ) ^ 4) = (14 * R) ^ 2 := by
      rw [mul_pow, hR_sq]; ring
    nlinarith only [hmul_d, hlhs, hrhs, show 0 ≤ (7 / (1 - γ)) * ((d : ℝ) * I_log) by positivity,
      show 0 ≤ R by dsimp only [R]; positivity]
  have hLI_half : 1 / 2 ≤ L_eff * I_log := by
    have hT_le_T32 : (T : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hT32]; exact le_mul_of_one_le_right hT_pos.le hsqrtT1
    have hd_le : (d : ℝ) * (1 - γ) ^ 2 ≤ (d : ℝ) ^ 2 / (1 - γ) ^ 2 := by
      have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
      have h2 : (1 - γ) ^ 2 ≤ 1 / (1 - γ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos h1m 2)]
        simpa only [← pow_two] using pow_le_one₀ (sq_nonneg _) h1m2_le
      calc (d : ℝ) * (1 - γ) ^ 2 ≤ (d : ℝ) ^ 2 * (1 / (1 - γ) ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 2 / (1 - γ) ^ 2 := by ring
    have harg_gt : 1 < (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2) :=
      (one_lt_div (by positivity : 0 < (d : ℝ) * (1 - γ) ^ 2)).mpr
        (hd_le.trans_lt (hlarge.trans_le hT_le_T32))
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (hlog2_ge.trans (Real.log_le_log zero_lt_two (by linarith))).trans
      (le_mul_of_one_le_left hI_pos.le hL1)
  have h_3 : 3 * (T : ℝ) * (d : ℝ) * (1 / Real.sqrt (T : ℝ)) / (2 * (1 - γ)) ≤ 3 * R := by
    have heq : 3 * (T : ℝ) * (d : ℝ) * (1 / Real.sqrt (T : ℝ)) / (2 * (1 - γ)) =
        3 * (d : ℝ) * Real.sqrt (T : ℝ) / (2 * (1 - γ)) := by
      have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
      field_simp [h1m.ne', hsqrt_ne]; rw [Real.sq_sqrt hT_pos.le]
    rw [heq]
    have hprod := mul_le_mul_of_nonneg_left (h1m2_le.trans (by linarith : 1 ≤ 4 * (L_eff * I_log)))
      (by positivity : 0 ≤ 9 * (d : ℝ) ^ 2 * (T : ℝ))
    have hdiv := div_le_div_of_nonneg_right hprod (by positivity : 0 ≤ 4 * (1 - γ) ^ 4)
    have hlhs : 9 * (d : ℝ) ^ 2 * (T : ℝ) * (1 - γ) ^ 2 / (4 * (1 - γ) ^ 4) =
        (3 * (d : ℝ) * Real.sqrt (T : ℝ) / (2 * (1 - γ))) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]; field_simp [h1m.ne']; ring
    have hrhs : 9 * (d : ℝ) ^ 2 * (T : ℝ) * (4 * (L_eff * I_log)) / (4 * (1 - γ) ^ 4) =
        (3 * R) ^ 2 := by rw [mul_pow, hR_sq]; field_simp [h1m.ne']; norm_num
    nlinarith only [hdiv, hlhs, hrhs, show 0 ≤ 3 * (d : ℝ) * Real.sqrt (T : ℝ) / (2 * (1 - γ)) by
      positivity, show 0 ≤ R by dsimp only [R]; positivity]
  have h_2 : (d : ℝ) / (1 - γ) ≤ 2 * R := by
    have hle2 : 1 ≤ (T : ℝ) * (4 * (L_eff * I_log)) :=
      one_le_mul_of_one_le_of_one_le hT1 (by linarith)
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1m2_le.trans hle2) (sq_nonneg (d : ℝ))) (pow_nonneg h1m.le 4)
    have hlhs : (d : ℝ) ^ 2 * (1 - γ) ^ 2 / (1 - γ) ^ 4 = ((d : ℝ) / (1 - γ)) ^ 2 := by
      rw [div_pow]; field_simp [h1m.ne']
    have hrhs : (d : ℝ) ^ 2 * ((T : ℝ) * (4 * (L_eff * I_log))) / (1 - γ) ^ 4 = (2 * R) ^ 2 := by
      rw [mul_pow, hR_sq]; ring
    nlinarith only [hdiv, hlhs, hrhs, div_nonneg hd_pos.le h1m.le,
      show 0 ≤ R by dsimp only [R]; positivity]
  exact ⟨h_7, h_3, h_2⟩

private theorem discounted_linear_vac_regret_core
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
    {d T : ℕ} {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)}
    {μ_vec : Fin d → MeasureTheory.SignedMeasure S} {δ L_eff C_log : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL1 : 1 ≤ L_eff) (hC_log_nn : 0 ≤ C_log)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (Real.sqrt (((1 - M.γ) ^ 2 *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) /
        ((T : ℝ) * L_eff)))
      T μ ℱ)
    (hcover_le : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) ≤
      C_log * L_eff) :
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))
    1 - δ ≤ μ.real {ω | discountedRegret M ρ T (fun t ↦ run.π t ω) ≤
      (2688 * C_log + 21) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 *
        Real.sqrt (L_eff * I_log)} := by
  classical
  intro I_log
  let _ : IsProbabilityMeasure μ := run.isProb
  let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)
  let α : ℝ := Real.sqrt (((1 - M.γ) ^ 2 * I_log) / ((T : ℝ) * L_eff))
  let R : ℝ := (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L_eff * I_log)
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcardA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogA_pos : 0 < Real.log (Fintype.card A) := Real.log_pos (by linarith)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hI_pos : 0 < I_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hL_pos : 0 < L_eff := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  by_cases hsmall : (T : ℝ) ≤ (d : ℝ) ^ 2 / (1 - M.γ) ^ 2
  · have htriv_le_2R := small_T_triv_le_two_R hd hT M.γ_nonneg M.γ_lt_one hL1 hsmall
    have htriv_bound : (T : ℝ) / (1 - M.γ) ≤ (2688 * C_log + 21) * R :=
      htriv_le_2R.trans (mul_le_mul_of_nonneg_right (by linarith only [hC_log_nn]) hR_nn)
    have huniv : {ω : Ω | discountedRegret M ρ T (fun t ↦ run.π t ω) ≤
        (2688 * C_log + 21) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 *
          Real.sqrt (L_eff * I_log)} = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ω ↦ ?_
      have hπ_stat : ∀ t < T, IsStationaryPolicy (run.π t ω) := fun t ht ↦
        discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
          (run.π_mem t ht ω)
      have hint_opt : Integrable (discountedOptVVal M) ρ :=
        integrable_of_meas_bdd_regret ρ (measurable_discountedOptVVal M) fun s ↦ by
          rw [abs_of_nonneg (discountedOptVVal_nonneg M s)]; exact discountedOptVVal_le M s
      have hopt_le : discountedOptVInit M ρ ≤ 1 / (1 - M.γ) := by
        rw [discountedOptVInit_def]
        exact (integral_mono hint_opt (integrable_const _) (discountedOptVVal_le M)).trans_eq
          (by simp)
      have hreg_le : discountedRegret M ρ T (fun t ↦ run.π t ω) ≤ (T : ℝ) / (1 - M.γ) := by
        rw [discountedRegret_eq_sum_fin M ρ T (fun t ↦ run.π t ω) hπ_stat]
        calc ∑ i : Fin T, (discountedOptVInit M ρ -
                discountedVInit M ρ (run.π i.1 ω) (hπ_stat i.1 i.2))
            ≤ ∑ _i : Fin T, (1 / (1 - M.γ)) := Finset.sum_le_sum fun i _ ↦ by
              have hv_nn : 0 ≤ discountedVInit M ρ (run.π i.1 ω) (hπ_stat i.1 i.2) := by
                rw [discountedVInit_def]
                exact integral_nonneg (discountedVVal_nonneg M _ (hπ_stat i.1 i.2))
              linarith
          _ = (T : ℝ) / (1 - M.γ) := by simp [div_eq_mul_inv]
      refine hreg_le.trans (htriv_bound.trans_eq ?_)
      dsimp only [R]; ring
    rw [huniv, probReal_univ]; linarith
  · have hlarge : (d : ℝ) ^ 2 / (1 - M.γ) ^ 2 < (T : ℝ) := lt_of_not_ge hsmall
    have hcov_tot := large_T_covering_le (A := A) hd hT M.γ_lt_one hδ0 hδ1 hlarge
    obtain ⟨hbound_3, hbound_4, hbound_5⟩ :=
      large_T_value_terms_le hd hT M.γ_nonneg M.γ_lt_one hL1 hlarge
    have hprob := discounted_linear_loss_diff_bound_covering hT hB_pos hδ0 hδ1 hlin run
    refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
    have hloss_simp : ∀ t (ht : t < T),
        discountedEmpiricalLoss M (discountedLinearQClass M φ)
            (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
            (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) -
          discountedEmpiricalLoss M (discountedLinearQClass M φ)
            (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) (run.f t ω) (run.π t ω) ≤
        -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M (run.f t ω) sa (run.π t ω)
            ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
              (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
                (run.π_mem i.1 (i.2.trans ht) ω)))) +
          (2688 * C_log * (d : ℝ) * L_eff / (1 - M.γ) ^ 2) := fun t ht ↦ by
      refine (hω t ht).trans ?_
      have hsum_cov :
          (d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
            (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
            Real.log (Real.exp 1 + 1 / δ) +
            (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤
          14 * C_log * (d : ℝ) * L_eff :=
        hcov_tot.trans ((mul_le_mul_of_nonneg_left hcover_le (by positivity)).trans_eq (by ring))
      have hmul := mul_le_mul_of_nonneg_left hsum_cov (by positivity : 0 ≤ 192 / (1 - M.γ) ^ 2)
      linarith [show (192 / (1 - M.γ) ^ 2) * (14 * C_log * (d : ℝ) * L_eff) =
        2688 * C_log * (d : ℝ) * L_eff / (1 - M.γ) ^ 2 by ring]
    let S_t : Fin T → ℝ := fun t ↦ ∑ i : Fin t.1,
      ∫ sa, discountedSqBellmanErr M (run.f t.1 ω) sa (run.π t.1 ω)
        ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
          (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
            (run.π_mem i.1 (i.2.trans t.2) ω)))
    let S_bell : ℝ := ∑ t : Fin T, S_t t
    have hπ_stat : ∀ t < T, IsStationaryPolicy (run.π t ω) := fun t ht ↦
      discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
        (run.π_mem t ht ω)
    have hboltz := discounted_boltzmann_opt_vInit_gap hlin ρ hB_pos
    have hlogB_eq : Real.log (Fintype.card A) / B = (d : ℝ) / ((T : ℝ) * (1 - M.γ)) := by
      dsimp only [B]; field_simp [hlogA_pos.ne', h1m.ne', hd_pos.ne', hT_pos.ne']
    have hterm_i : (∑ t : Fin T,
          (discountedOptVInit M ρ - discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω))) ≤
        -(α / (2 * (1 - M.γ))) * S_bell +
          2688 * C_log * α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 +
          (d : ℝ) / (1 - M.γ) := by
      have heach : ∀ t : Fin T,
          discountedOptVInit M ρ - discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω) ≤
          -(α / (2 * (1 - M.γ))) * S_t t +
            (2688 * C_log * α * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 +
              (d : ℝ) / ((T : ℝ) * (1 - M.γ))) := fun t ↦ by
        have hopt := run.proxyVInit_diff_le t.2 ω hlin.discountedOptQVal_mem_linearQClass
          (hlin.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass hB_pos.le)
        have hloss := mul_le_mul_of_nonneg_left (hloss_simp t.1 t.2) (div_nonneg hα_pos.le h1m.le)
        have halg : (α / (1 - M.γ)) * (-(1 / 2) * S_t t +
            2688 * C_log * (d : ℝ) * L_eff / (1 - M.γ) ^ 2) =
            -(α / (2 * (1 - M.γ))) * S_t t +
            2688 * C_log * α * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 := by
          field_simp [h1m.ne']
        linarith only [hopt, hloss, halg, hboltz.2, hlogB_eq]
      calc (∑ t : Fin T,
            (discountedOptVInit M ρ - discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω)))
          ≤ ∑ t : Fin T, (-(α / (2 * (1 - M.γ))) * S_t t +
              (2688 * C_log * α * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 +
                (d : ℝ) / ((T : ℝ) * (1 - M.γ)))) := Finset.sum_le_sum fun t _ ↦ heach t
        _ = -(α / (2 * (1 - M.γ))) * S_bell +
              2688 * C_log * α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 +
              (d : ℝ) / (1 - M.γ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            change -(α / (2 * (1 - M.γ))) * S_bell + _ = _
            field_simp [hT_pos.ne', h1m.ne']; ring
    have hterm_ii := discounted_linear_value_diff_bound hlin ρ T (fun t ↦ run.f t ω)
      (fun t ht ↦ run.f_mem t ht ω) (fun t ↦ run.π t ω) hπ_stat
      (half_pos hα_pos) (one_div_pos.mpr (Real.sqrt_pos.mpr hT_pos))
    have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt (T : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hinfo_eq : discountedLinearInfoDim M d T (1 / Real.sqrt (T : ℝ)) = (d : ℝ) * I_log := by
      rw [discountedLinearInfoDim_apply]; congr 2; rw [hT32]; field_simp [hT_pos.ne']
    have hR_sq : R ^ 2 = (d : ℝ) ^ 2 * (T : ℝ) * (L_eff * I_log) / (1 - M.γ) ^ 4 := by
      dsimp only [R]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hT_pos.le,
        Real.sq_sqrt (mul_nonneg hL_pos.le hI_pos.le)]
      ring
    have hα_sq : α ^ 2 = ((1 - M.γ) ^ 2 * I_log) / ((T : ℝ) * L_eff) := Real.sq_sqrt (by positivity)
    have hbound_1 : α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 = R := by
      have hsq : (α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3) ^ 2 = R ^ 2 := by
        calc (α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3) ^ 2
            = α ^ 2 * (T : ℝ) ^ 2 * (d : ℝ) ^ 2 * L_eff ^ 2 / ((1 - M.γ) ^ 3) ^ 2 := by
                field_simp [h1m.ne']
          _ = (((1 - M.γ) ^ 2 * I_log) / ((T : ℝ) * L_eff)) * (T : ℝ) ^ 2 * (d : ℝ) ^ 2 *
                L_eff ^ 2 / ((1 - M.γ) ^ 3) ^ 2 := by rw [hα_sq]
          _ = (d : ℝ) ^ 2 * (T : ℝ) * (L_eff * I_log) / (1 - M.γ) ^ 4 := by
                field_simp [h1m.ne', hT_pos.ne', hL_pos.ne']
          _ = R ^ 2 := hR_sq.symm
      nlinarith only [hsq, hR_nn,
        show 0 ≤ α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 by positivity]
    have hbound_2 : (1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log) = 2 * R := by
      have hsq : ((1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log)) ^ 2 = (2 * R) ^ 2 := by
        calc ((1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log)) ^ 2
            = 4 * ((d : ℝ) ^ 2 * I_log ^ 2) / (α ^ 2 * (1 - M.γ) ^ 2) := by
                field_simp [hα_pos.ne', h1m.ne']; norm_num
          _ = 4 * ((d : ℝ) ^ 2 * I_log ^ 2) /
                ((((1 - M.γ) ^ 2 * I_log) / ((T : ℝ) * L_eff)) * (1 - M.γ) ^ 2) := by rw [hα_sq]
          _ = 4 * ((d : ℝ) ^ 2 * (T : ℝ) * (L_eff * I_log) / (1 - M.γ) ^ 4) := by
                field_simp [h1m.ne', hT_pos.ne', hL_pos.ne', hI_pos.ne']
          _ = (2 * R) ^ 2 := by rw [mul_pow, hR_sq]; ring
      nlinarith only [hsq, hR_nn, show 0 ≤ (1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log) by
        positivity]
    have hreg_decomp : discountedRegret M ρ T (fun t ↦ run.π t ω) =
        (∑ t : Fin T, (discountedOptVInit M ρ -
          discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω))) +
        ∑ t : Fin T, (discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω) -
          discountedVInit M ρ (run.π t.1 ω) (hπ_stat t.1 t.2)) := by
      rw [discountedRegret_eq_sum_fin M ρ T (fun t ↦ run.π t ω) hπ_stat, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hterm_ii_abs : (∑ t : Fin T, (discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω) -
          discountedVInit M ρ (run.π t.1 ω) (hπ_stat t.1 t.2))) ≤
        (α / (2 * (1 - M.γ))) * S_bell +
          (7 / (1 - M.γ) + 1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log) +
          3 * (T : ℝ) * (d : ℝ) * (1 / Real.sqrt (T : ℝ)) / (2 * (1 - M.γ)) := by
      have hle_abs := Finset.sum_le_sum fun (t : Fin T) (_ : t ∈ Finset.univ) ↦
        le_abs_self (discountedProxyVInit ρ (run.f t.1 ω) (run.π t.1 ω) -
          discountedVInit M ρ (run.π t.1 ω) (hπ_stat t.1 t.2))
      have hS_eq : ((α / 2) / (1 - M.γ)) * ∑ t : Fin T, ∑ i : Fin t.1,
            (∫ sa, discountedSqBellmanErr M (run.f t.1 ω) sa (run.π t.1 ω)
              ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
                (hπ_stat i.1 (i.2.trans t.2)))) =
          (α / (2 * (1 - M.γ))) * S_bell := by
        change ((α / 2) / (1 - M.γ)) * S_bell = (α / (2 * (1 - M.γ))) * S_bell
        field_simp [h1m.ne']
      rw [hinfo_eq, hS_eq] at hterm_ii
      exact hle_abs.trans hterm_ii
    have hadd := add_le_add hterm_i hterm_ii_abs
    rw [← hreg_decomp] at hadd
    have hsplit1 : 2688 * C_log * α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 =
        2688 * C_log * (α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3) := by ring
    have hsplit2 : (7 / (1 - M.γ) + 1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log) =
        (7 / (1 - M.γ)) * ((d : ℝ) * I_log) +
        (1 / ((α / 2) * (1 - M.γ))) * ((d : ℝ) * I_log) := by ring
    have hbound_c : 2688 * C_log * α * (T : ℝ) * (d : ℝ) * L_eff / (1 - M.γ) ^ 3 =
        2688 * C_log * R := by rw [hsplit1, hbound_1]
    have hfin : discountedRegret M ρ T (fun t ↦ run.π t ω) ≤ (2688 * C_log + 21) * R := by
      linarith only [hadd, hsplit2, hbound_c, hbound_2, hbound_3, hbound_4, hbound_5]
    refine hfin.trans_eq ?_
    dsimp only [R]; ring

/-- **Infinite-horizon linear-MDP VAC regret bound (`thm:Q_opt_regret_infinite`)**. -/
theorem discounted_linear_vac_regret_bound
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
    {d T : ℕ} {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)}
    {μ_vec : Fin d → MeasureTheory.SignedMeasure S} {δ : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (Real.sqrt (((1 - M.γ) ^ 2 *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) /
        ((T : ℝ) * Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ))))
      T μ ℱ) :
    let L : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))
    1 - δ ≤ μ.real {ω | discountedRegret M ρ T (fun t ↦ run.π t ω) ≤
      (2709 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log)} := by
  intro L I_log
  have hcardA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [show 0 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ by positivity]))
  have hcore := discounted_linear_vac_regret_core hd hT hδ0 hδ1 hL1 zero_le_one hlin run
    (by simp only [one_mul]; exact le_rfl)
  simpa only [show (2688 : ℝ) * 1 + 21 = 2709 by norm_num] using hcore

/-- **Verbatim unshifted-logarithm corollary of `discounted_linear_vac_regret_bound`** under the
threshold condition `Real.exp 1 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ`. -/
theorem discounted_linear_vac_regret_bound_of_exp_le
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
    {d T : ℕ} {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)}
    {μ_vec : Fin d → MeasureTheory.SignedMeasure S} {δ : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hexp : Real.exp 1 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (Real.sqrt (((1 - M.γ) ^ 2 *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) /
        ((T : ℝ) * Real.log (Real.log (Fintype.card A) * (T : ℝ) / δ))))
      T μ ℱ) :
    let L : ℝ := Real.log (Real.log (Fintype.card A) * (T : ℝ) / δ)
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))
    1 - δ ≤ μ.real {ω | discountedRegret M ρ T (fun t ↦ run.π t ω) ≤
      (5418 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log)} := by
  intro L I_log
  let _ : IsProbabilityMeasure μ := run.isProb
  have hL1 : 1 ≤ L := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hcover_le : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) ≤ 2 * L := by
    have hX_pos : 0 < Real.log (Fintype.card A) * (T : ℝ) / δ :=
      lt_of_lt_of_le (Real.exp_pos 1) hexp
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    calc Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
        ≤ Real.log (2 * (Real.log (Fintype.card A) * (T : ℝ) / δ)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + L := Real.log_mul two_ne_zero hX_pos.ne'
      _ ≤ 2 * L := by linarith
  have hcore := discounted_linear_vac_regret_core hd hT hδ0 hδ1 hL1 zero_le_two hlin run hcover_le
  refine hcore.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_)
  have hrhs_nn : 0 ≤ (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log) :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)) (sq_nonneg _))
      (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right (by norm_num : (2688 : ℝ) * 2 + 21 ≤ 5418) hrhs_nn
  linarith [show (2688 * 2 + 21 : ℝ) *
      ((d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log)) =
    (2688 * 2 + 21 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 *
      Real.sqrt (L * I_log) by ring,
    show (5418 : ℝ) * ((d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log)) =
    5418 * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log) by ring]

/-! ### 2. Iteration and Sample Complexity Corollaries -/

/-- **Best-iterate policy suboptimality bound** over `T` rounds of infinite-horizon VAC. -/
theorem discounted_linear_vac_min_suboptimality
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
    {d T : ℕ} {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)}
    {μ_vec : Fin d → MeasureTheory.SignedMeasure S} {δ : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (Real.sqrt (((1 - M.γ) ^ 2 *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) /
        ((T : ℝ) * Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ))))
      T μ ℱ) :
    let L : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))
    1 - δ ≤ μ.real {ω | (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
      (fun t ↦ discountedOptVInit M ρ - discountedPolicyVInit M ρ (run.π t ω)) ≤
      (2709 : ℝ) * (d : ℝ) / ((1 - M.γ) ^ 2 * Real.sqrt (T : ℝ)) * Real.sqrt (L * I_log)} := by
  intro L I_log
  let _ : IsProbabilityMeasure μ := run.isProb
  refine (discounted_linear_vac_regret_bound hd hT hδ0 hδ1 hlin run).trans
    (measureReal_mono fun ω hω ↦ ?_)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hdiv := (inf'_suboptimality_le_discountedRegret_div M ρ hT (fun t ↦ run.π t ω)).trans
    (div_le_div_of_nonneg_right hω hT_pos.le)
  refine hdiv.trans_eq ?_
  calc (2709 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log) / (T : ℝ)
      = (2709 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) / (1 - M.γ) ^ 2 * Real.sqrt (L * I_log) /
          (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by rw [Real.mul_self_sqrt hT_pos.le]
    _ = (2709 : ℝ) * (d : ℝ) / ((1 - M.γ) ^ 2 * Real.sqrt (T : ℝ)) * Real.sqrt (L * I_log) := by
          field_simp [M.one_sub_γ_ne_zero, hsqrt_ne]

/-- **Iteration and expected total sample complexity bound** for infinite-horizon VAC. -/
theorem discounted_linear_vac_sample_complexity
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
    {d T : ℕ} {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)}
    {μ_vec : Fin d → MeasureTheory.SignedMeasure S} {δ ε : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    (hhorizon : (2709 : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((1 - M.γ) ^ 4 * ε ^ 2) *
      (Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) ≤ (T : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ
        ((T : ℝ) * Real.log (Fintype.card A) * (1 - M.γ) / (d : ℝ)))
      (Real.sqrt (((1 - M.γ) ^ 2 *
        Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))) /
        ((T : ℝ) * Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ))))
      T μ ℱ) :
    1 - δ ≤ μ.real {ω | (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
      (fun t ↦ discountedOptVInit M ρ - discountedPolicyVInit M ρ (run.π t ω)) ≤ ε} ∧
    (T : ℝ) * (∫ h : ℕ, ((h : ℝ) + 1) ∂(geometricStopMeasure M)) = (T : ℝ) / (1 - M.γ) := by
  let _ : IsProbabilityMeasure μ := run.isProb
  refine ⟨(discounted_linear_vac_min_suboptimality hd hT hδ0 hδ1 hlin run).trans
    (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_), ?_⟩
  · let L : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - M.γ) ^ 2))
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hL_nn : 0 ≤ L := Real.log_nonneg (by
      have hcardA : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      have hlogA_nn : 0 ≤ Real.log (Fintype.card A) := Real.log_nonneg hcardA
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0),
        show 0 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ by positivity])
    have hI_nn : 0 ≤ I_log := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hlhs : (2709 * (d : ℝ) / ((1 - M.γ) ^ 2 * Real.sqrt (T : ℝ)) * Real.sqrt (L * I_log)) ^ 2 =
        ((2709 : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((1 - M.γ) ^ 4 * ε ^ 2) * (L * I_log)) *
          (ε ^ 2 / (T : ℝ)) := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le,
        Real.sq_sqrt (mul_nonneg hL_nn hI_nn)]
      field_simp [M.one_sub_γ_ne_zero, hε.ne', hT_pos.ne']
    have hmul : (2709 : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((1 - M.γ) ^ 4 * ε ^ 2) * (L * I_log) *
        (ε ^ 2 / (T : ℝ)) ≤ ε ^ 2 :=
      (mul_le_mul_of_nonneg_right hhorizon (by positivity : 0 ≤ ε ^ 2 / (T : ℝ))).trans_eq (by
        field_simp [hT_pos.ne'])
    nlinarith only [hlhs, hmul, show 0 ≤ 2709 * (d : ℝ) / ((1 - M.γ) ^ 2 * Real.sqrt (T : ℝ)) *
      Real.sqrt (L * I_log) by positivity, hε]
  · rw [integral_geometricStopMeasure_add_one M]; ring

private theorem log_le_inv_mul_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Real.log x ≤ (1 / p) * x ^ p := by
  have h1 : p * Real.log x ≤ x ^ p - 1 := by
    rw [← Real.log_rpow hx]; exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  have hmul := mul_le_mul_of_nonneg_left (by linarith : p * Real.log x ≤ x ^ p)
    (one_div_pos.mpr hp).le
  refine (le_of_eq ?_).trans hmul
  field_simp [hp.ne']

/-- **Existence of a polynomial-logarithmic horizon** `T > 0` satisfying the sample-complexity
threshold of `discounted_linear_vac_sample_complexity`. -/
theorem exists_discounted_vac_polylog_horizon
    {A : Type*} [Fintype A] [Nontrivial A] {d : ℕ} {γ δ ε : ℝ}
    (hd : 0 < d) (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧
      (2709 : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((1 - γ) ^ 4 * ε ^ 2) *
        (Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) *
          Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2))) ≤ (T : ℝ) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcardA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) := Real.log_nonneg (by linarith)
  let K : ℝ := (2709 : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((1 - γ) ^ 4 * ε ^ 2)
  let C₁ : ℝ := 4 * (Real.exp 1 + Real.log (Fintype.card A) / δ) ^ (1 / 4 : ℝ)
  let C₂ : ℝ := 6 * (1 + 1 / ((d : ℝ) * (1 - γ) ^ 2)) ^ (1 / 6 : ℝ)
  obtain ⟨N, hN_ge⟩ := exists_nat_ge (max 1 (K * (C₁ * C₂)))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left 1 _).trans hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hN_bound : K * (C₁ * C₂) ≤ (N : ℝ) := (le_max_right 1 _).trans hN_ge
  have hN_nat_pos : 0 < N := Nat.cast_pos.mp hN_pos
  refine ⟨N ^ 4, pow_pos hN_nat_pos 4, ?_⟩
  have hT_cast : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ) ^ 4 := by push_cast; rfl
  rw [hT_cast]
  have hN4_ge1 : 1 ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  have hL_le : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ) ≤
      C₁ * (N : ℝ) := by
    have harg_le : Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ ≤
        (Real.exp 1 + Real.log (Fintype.card A) / δ) * (N : ℝ) ^ 4 := by
      have he_le := le_mul_of_one_le_right (Real.exp_pos 1).le hN4_ge1
      nlinarith only [he_le, show Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ =
        (Real.log (Fintype.card A) / δ) * (N : ℝ) ^ 4 by ring]
    have hlog1 : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ) ≤
        4 * (Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ) ^ (1 / 4 : ℝ) := by
      simpa [one_div] using log_le_inv_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4) (by positivity)
    have hrpow_le := Real.rpow_le_rpow (by positivity) harg_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) (by positivity),
      show ((N : ℝ) ^ 4) ^ (1 / 4 : ℝ) = (N : ℝ) by
        rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_mul hN_pos.le]; norm_num] at hrpow_le
    dsimp only [C₁]; linarith only [hlog1, hrpow_le]
  have hI_le : Real.log (1 + ((N : ℝ) ^ 4) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)) ≤
      C₂ * (N : ℝ) := by
    have hN432 : ((N : ℝ) ^ 4) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_mul hN_pos.le]; norm_num
    rw [hN432]
    have hN6_ge1 : 1 ≤ (N : ℝ) ^ 6 := one_le_pow₀ hN1
    have harg_le : 1 + (N : ℝ) ^ 6 / ((d : ℝ) * (1 - γ) ^ 2) ≤
        (1 + 1 / ((d : ℝ) * (1 - γ) ^ 2)) * (N : ℝ) ^ 6 := by
      nlinarith only [hN6_ge1, show (N : ℝ) ^ 6 / ((d : ℝ) * (1 - γ) ^ 2) =
        (1 / ((d : ℝ) * (1 - γ) ^ 2)) * (N : ℝ) ^ 6 by ring]
    have hlog1 : Real.log (1 + (N : ℝ) ^ 6 / ((d : ℝ) * (1 - γ) ^ 2)) ≤
        6 * (1 + (N : ℝ) ^ 6 / ((d : ℝ) * (1 - γ) ^ 2)) ^ (1 / 6 : ℝ) := by
      simpa [one_div] using log_le_inv_mul_rpow (by norm_num : (0 : ℝ) < 1 / 6) (by positivity)
    have hrpow_le := Real.rpow_le_rpow (by positivity) harg_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (by positivity) (by positivity),
      show ((N : ℝ) ^ 6) ^ (1 / 6 : ℝ) = (N : ℝ) by
        rw [← Real.rpow_natCast (N : ℝ) 6, ← Real.rpow_mul hN_pos.le]; norm_num] at hrpow_le
    dsimp only [C₂]; linarith only [hlog1, hrpow_le]
  have hI_nn : 0 ≤ Real.log (1 + ((N : ℝ) ^ 4) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hprod : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ) *
      Real.log (1 + ((N : ℝ) ^ 4) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)) ≤
      (C₁ * C₂) * (N : ℝ) ^ 2 :=
    (mul_le_mul hL_le hI_le hI_nn (by positivity)).trans_eq (by ring)
  calc K * (Real.log (Real.exp 1 + Real.log (Fintype.card A) * (N : ℝ) ^ 4 / δ) *
          Real.log (1 + ((N : ℝ) ^ 4) ^ (3 / 2 : ℝ) / ((d : ℝ) * (1 - γ) ^ 2)))
      ≤ K * ((C₁ * C₂) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by dsimp only [K]; positivity)
    _ = (K * (C₁ * C₂)) * (N : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hN_bound (sq_nonneg _)
    _ = (N : ℝ) ^ 3 := by ring
    _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num : 3 ≤ 4)

end LinearRegret

/-! ### 3. Unshifted-Logarithm Counterexample -/

section Counterexample

private def ceInfMDP : DiscountedMDP Unit Bool where
  P := Kernel.const (Unit × Bool) (Measure.dirac ())
  isMarkov := inferInstance
  r sa := if sa.2 then 1 else 0
  measurable_r := Measurable.of_discrete
  r_nonneg sa := by cases sa.2 <;> norm_num
  r_le_one sa := by cases sa.2 <;> norm_num
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def ceInfPhi : Unit × Bool → EuclideanSpace ℝ (Fin 2)
  | (_, false) => WithLp.toLp 2 ![1, 0]
  | (_, true) => WithLp.toLp 2 ![0, 1]

private def ceInfZeta : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private def ceInfMuVec : Fin 2 → MeasureTheory.SignedMeasure Unit :=
  ![(Measure.dirac ()).toSignedMeasure, (Measure.dirac ()).toSignedMeasure]

private theorem isDiscountedLinearMDP_ceInf :
    IsDiscountedLinearMDP ceInfMDP 2 ceInfPhi ceInfZeta ceInfMuVec := by
  refine
    { measurable_φ := Measurable.of_discrete
      norm_φ_le := fun sa ↦ ?_
      norm_ζ_le := ?_
      norm_μ_le := ?_
      r_linear := fun sa ↦ ?_
      P_linear := fun sa E hE ↦ ?_ }
  · have hsq : ‖ceInfPhi sa‖ ^ 2 = 1 := by
      rcases sa with ⟨⟨⟩, _ | _⟩ <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [ceInfPhi]
    nlinarith [norm_nonneg (ceInfPhi sa)]
  · have hsq : ‖ceInfZeta‖ ^ 2 ≤ (Real.sqrt (2 : ℕ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (Nat.cast_nonneg 2)]
      simp [ceInfZeta]
    nlinarith [norm_nonneg ceInfZeta, Real.sqrt_nonneg (2 : ℕ)]
  · let jDirac : JordanDecomposition Unit :=
      ⟨Measure.dirac (), 0, Measure.MutuallySingular.zero_right⟩
    have hj_eq : (Measure.dirac ()).toSignedMeasure.toJordanDecomposition = jDirac :=
      SignedMeasure.toJordanDecomposition_eq (by simp [jDirac, JordanDecomposition.toSignedMeasure])
    have htv : ((Measure.dirac ()).toSignedMeasure.totalVariation Set.univ).toReal = 1 := by
      have htv_def : (Measure.dirac ()).toSignedMeasure.totalVariation =
          (Measure.dirac ()).toSignedMeasure.toJordanDecomposition.posPart +
            (Measure.dirac ()).toSignedMeasure.toJordanDecomposition.negPart := rfl
      rw [htv_def, hj_eq]; simp [jDirac]
    rw [discountedSignedMeasureTVNorm_apply, Fin.sum_univ_two]
    simp only [ceInfMuVec, Matrix.cons_val_zero, Matrix.cons_val_one, htv]; norm_num
  · rcases sa with ⟨⟨⟩, _ | _⟩ <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ceInfMDP, ceInfPhi, ceInfZeta]
  · rcases sa with ⟨⟨⟩, _ | _⟩ <;>
      · rw [Fin.sum_univ_two]
        simp [ceInfMDP, Kernel.const_apply, ceInfPhi, ceInfMuVec,
          Measure.toSignedMeasure_apply_measurable hE, Measure.real_def]

private theorem ceInfMDP_optVals :
    discountedOptVVal ceInfMDP () = 2 ∧ discountedOptQVal ceInfMDP ((), false) = 1 ∧
      discountedOptQVal ceInfMDP ((), true) = 2 := by
  have hbell : ∀ sa, discountedOptQVal ceInfMDP sa =
      ceInfMDP.r sa + (1 / 2) * discountedOptVVal ceInfMDP () := fun sa ↦ by
    rw [discountedOptQVal_eq_bellmanOpt ceInfMDP sa]
    have hP : ceInfMDP.P sa = Measure.dirac () := rfl
    have hγ : ceInfMDP.γ = 1 / 2 := rfl
    rw [hP, hγ, integral_dirac]
  have hf := hbell ((), false)
  have hr0 : ceInfMDP.r ((), false) = 0 := rfl
  rw [hr0, zero_add] at hf
  have ht := hbell ((), true); have hr1 : ceInfMDP.r ((), true) = 1 := rfl; rw [hr1] at ht
  have hv_eq : discountedOptVVal ceInfMDP () =
      max (discountedOptQVal ceInfMDP ((), false)) (discountedOptQVal ceInfMDP ((), true)) := by
    rw [discountedOptVVal_apply]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) (max_le
      (Finset.le_sup' (fun a ↦ discountedOptQVal ceInfMDP ((), a)) (Finset.mem_univ false))
      (Finset.le_sup' (fun a ↦ discountedOptQVal ceInfMDP ((), a)) (Finset.mem_univ true)))
    cases a; exacts [le_max_left _ _, le_max_right _ _]
  have hv : discountedOptVVal ceInfMDP () = 2 := by
    rw [hf, ht, max_eq_right (by linarith)] at hv_eq; linarith
  exact ⟨hv, by linarith, by linarith⟩

private theorem ceInfMDP_vInit_eq {π : Unit → Bool → ℝ} (hπ : IsStationaryPolicy π) :
    discountedVInit ceInfMDP (Measure.dirac ()) π hπ = 2 * π () true := by
  have hbell : ∀ sa, discountedQVal ceInfMDP π hπ sa =
      ceInfMDP.r sa + (1 / 2) * discountedVVal ceInfMDP π hπ () := fun sa ↦ by
    rw [discountedQVal_eq_bellmanOp_apply ceInfMDP π hπ sa, discountedBellmanOp_apply]
    have hP : ceInfMDP.P sa = Measure.dirac () := rfl
    have hγ : ceInfMDP.γ = 1 / 2 := rfl
    rw [hP, hγ, integral_dirac, discountedVVal_apply]
  have hqf := hbell ((), false)
  have hr0 : ceInfMDP.r ((), false) = 0 := rfl
  rw [hr0, zero_add] at hqf
  have hqt := hbell ((), true); have hr1 : ceInfMDP.r ((), true) = 1 := rfl; rw [hr1] at hqt
  have hsum : π () false + π () true = 1 := by
    have h := hπ.sum_eq_one (); rwa [Fintype.sum_bool, add_comm] at h
  have hv_eq : discountedVVal ceInfMDP π hπ () =
      (1 / 2) * discountedVVal ceInfMDP π hπ () + π () true := by
    nth_rw 1 [discountedVVal_apply]
    rw [discountedProxyV_apply, Fintype.sum_bool, hqf, hqt]
    calc π () true * (1 + 1 / 2 * discountedVVal ceInfMDP π hπ ()) +
          π () false * (1 / 2 * discountedVVal ceInfMDP π hπ ())
        = (π () false + π () true) * (1 / 2 * discountedVVal ceInfMDP π hπ ()) + π () true := by
          ring
      _ = 1 / 2 * discountedVVal ceInfMDP π hπ () + π () true := by rw [hsum, one_mul]
  rw [discountedVInit_def, integral_dirac]; linarith

private theorem ceInfMDP_logLinear_regret_ge {π : Unit → Bool → ℝ}
    (hπ : π ∈ discountedLogLinearPolicyClass ceInfMDP ceInfPhi
      ((1 : ℝ) * Real.log (Fintype.card Bool) * (1 - ceInfMDP.γ) / (2 : ℝ))) :
    2 / 3 ≤ discountedOptVInit ceInfMDP (Measure.dirac ()) -
      discountedPolicyVInit ceInfMDP (Measure.dirac ()) π := by
  rcases mem_discountedLogLinearPolicyClass_iff.mp hπ with ⟨w, hw_mem, rfl⟩
  rw [mem_discountedLogLinearParamSet_iff] at hw_mem
  have hw_le : ‖w‖ ≤ Real.log 2 / Real.sqrt 2 := by
    refine hw_mem.trans_eq ?_
    have hγ : (1 - ceInfMDP.γ) = 1 / 2 := by simp [ceInfMDP]; norm_num
    rw [Fintype.card_bool, Nat.cast_ofNat, hγ]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]
  have hdiff_le : w.ofLp 1 - w.ofLp 0 ≤ Real.log 2 := by
    have hsq_norm : ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hsq_diff : (w.ofLp 1 - w.ofLp 0) ^ 2 ≤ (Real.log 2) ^ 2 := by
      have h1 : (w.ofLp 1 - w.ofLp 0) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
        rw [hsq_norm]; nlinarith [sq_nonneg (w.ofLp 0 + w.ofLp 1)]
      have h2 : ‖w‖ ^ 2 ≤ (Real.log 2 / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      have h3 : 2 * (Real.log 2 / Real.sqrt 2) ^ 2 = (Real.log 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hstat := isStationaryPolicy_discountedLogLinearPolicy (S := Unit) (A := Bool)
    isDiscountedLinearMDP_ceInf.measurable_φ w
  have hin0 : inner ℝ (ceInfPhi ((), false)) w = w.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ceInfPhi]
  have hin1 : inner ℝ (ceInfPhi ((), true)) w = w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ceInfPhi]
  have hpi_true_le : discountedLogLinearPolicy ceInfPhi w () true ≤ 2 / 3 := by
    rw [discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool, hin0, hin1]
    have hexp0 : 0 < Real.exp (w.ofLp 0) := Real.exp_pos _
    have hexp1 : 0 < Real.exp (w.ofLp 1) := Real.exp_pos _
    have hexp_ratio : Real.exp (w.ofLp 1) ≤ 2 * Real.exp (w.ofLp 0) := by
      calc Real.exp (w.ofLp 1) ≤ Real.exp (w.ofLp 0 + Real.log 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (w.ofLp 0) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = 2 * Real.exp (w.ofLp 0) := by rw [Real.exp_log zero_lt_two]; ring
    rw [div_le_iff₀ (by positivity)]; linarith
  have hoptV : discountedOptVInit ceInfMDP (Measure.dirac ()) = 2 := by
    rw [discountedOptVInit_def, integral_dirac, ceInfMDP_optVals.1]
  rw [discountedPolicyVInit_eq ceInfMDP (Measure.dirac ()) hstat,
    ceInfMDP_vInit_eq hstat, hoptV]
  linarith

private def ceInfMeas : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private theorem isProbabilityMeasure_ceInfMeas : IsProbabilityMeasure ceInfMeas :=
  ⟨by
    simp only [ceInfMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private def ceInfFilt : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by cases i with | zero => exact bot_le | succ i => cases j with
    | zero => omega | succ j => exact le_rfl
  le' | 0 => bot_le | _ + 1 => le_rfl

private def ceInfF0 : Unit × Bool → ℝ :=
  discountedLinearQFunc ceInfPhi (WithLp.toLp 2 ![2, 2])

private theorem ceInfF0_mem : ceInfF0 ∈ discountedLinearQClass ceInfMDP ceInfPhi := by
  rw [mem_discountedLinearQClass_iff]
  refine ⟨WithLp.toLp 2 ![2, 2], ?_, rfl⟩
  rw [mem_discountedLinearQParamSet_iff]
  refine ⟨?_, fun sa ↦ ?_⟩
  · have hnsq : ‖WithLp.toLp 2 (![2, 2] : Fin 2 → ℝ)‖ ^ 2 =
        (Real.sqrt (2 : ℕ) / (1 - ceInfMDP.γ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, div_pow, Real.sq_sqrt (Nat.cast_nonneg 2)]
      simp [ceInfMDP]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (![2, 2] : Fin 2 → ℝ)),
      div_nonneg (Real.sqrt_nonneg (2 : ℕ)) ceInfMDP.one_sub_γ_pos.le]
  · rcases sa with ⟨⟨⟩, _ | _⟩ <;>
      · rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [ceInfMDP, ceInfPhi]; norm_num

private theorem ceInfF0_eq_two (sa : Unit × Bool) : ceInfF0 sa = 2 := by
  rcases sa with ⟨⟨⟩, _ | _⟩ <;>
    · dsimp only [ceInfF0]; rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [ceInfPhi]

private def ceInfPi0 : Unit → Bool → ℝ := discountedLogLinearPolicy ceInfPhi 0

private theorem ceInfPi0_eval : ceInfPi0 () false = 1 / 2 ∧ ceInfPi0 () true = 1 / 2 := by
  simp only [ceInfPi0, discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
    inner_zero_right, Real.exp_zero]
  constructor <;> norm_num

private theorem ceInf_samplerOutputMeasure (hπ₀ : IsStationaryPolicy ceInfPi0) :
    samplerOutputMeasure ceInfMDP (Measure.dirac ()) ceInfPi0 hπ₀ =
      (initStateActionMeasure (Measure.dirac ()) ceInfPi0 hπ₀) ⊗ₘ ceInfMDP.P := by
  let ν₀ := initStateActionMeasure (Measure.dirac ()) ceInfPi0 hπ₀
  let κ := saTransitionKernel ceInfMDP ceInfPi0 hπ₀
  have hκ_const : κ = Kernel.const (Unit × Bool) ν₀ := by
    ext sa E hE; rw [Kernel.const_apply]
    change (saTransitionKernel ceInfMDP ceInfPi0 hπ₀ sa) E = ν₀ E
    dsimp only [ν₀]
    rw [saTransitionKernel_def, Kernel.comp_apply, show ceInfMDP.P sa = Measure.dirac () from rfl,
      Measure.dirac_bind (Kernel.measurable _), initStateActionMeasure_def,
      Measure.dirac_bind (Kernel.measurable _)]
  have hpow_eq : ∀ h : ℕ, ((κ ^ h) ∘ₘ ν₀) = ν₀ := fun h ↦ by
    induction h with
    | zero => change (Kernel.id ∘ₘ ν₀) = ν₀; exact Measure.id_comp
    | succ h ih =>
      rw [add_comm h 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih, hκ_const]
      have : IsProbabilityMeasure ν₀ := instIsProbabilityMeasureInitStateActionMeasure _ _ _
      rw [show (Kernel.const (Unit × Bool) ν₀ ∘ₘ ν₀) = ν₀.bind (fun _ ↦ ν₀) from rfl,
        Measure.bind_const, measure_univ, one_smul]
  have hvis_eq : discountedVisitationMeasure ceInfMDP (Measure.dirac ()) ceInfPi0 hπ₀ = ν₀ := by
    rw [discountedVisitationMeasure_def]
    simp_rw [show ∀ h : ℕ, ((saTransitionKernel ceInfMDP ceInfPi0 hπ₀ ^ h) ∘ₘ
        initStateActionMeasure (Measure.dirac ()) ceInfPi0 hπ₀) = ν₀ from hpow_eq]
    ext E hE
    rw [Measure.sum_apply _ hE]; simp only [smul_apply, smul_eq_mul]
    have hsum_eq : (∑' h : ℕ, ENNReal.ofReal ((1 - ceInfMDP.γ) * ceInfMDP.γ ^ h) * ν₀ E) =
        (∑' h : ℕ, ENNReal.ofReal ((1 - ceInfMDP.γ) * ceInfMDP.γ ^ h)) * ν₀ E :=
      ENNReal.tsum_mul_right
    have h1 : (∑' h : ℕ, ENNReal.ofReal ((1 - ceInfMDP.γ) * ceInfMDP.γ ^ h)) = 1 := by
      have hgeom := (hasSum_geometric_of_lt_one ceInfMDP.γ_nonneg ceInfMDP.γ_lt_one).mul_left
        (1 - ceInfMDP.γ)
      rw [mul_inv_cancel₀ ceInfMDP.one_sub_γ_ne_zero] at hgeom
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun h ↦ mul_nonneg ceInfMDP.one_sub_γ_pos.le
        (pow_nonneg ceInfMDP.γ_nonneg h)) hgeom.summable, hgeom.tsum_eq, ENNReal.ofReal_one]
    rw [hsum_eq, h1, one_mul]
  rw [samplerOutputMeasure_eq_compProd, hvis_eq]

private def ceInfRun {B : ℝ} (hB : 0 ≤ B) (α : ℝ) :
    DiscountedVACRun ceInfMDP (Measure.dirac ()) (discountedLinearQClass ceInfMDP ceInfPhi)
      (discountedLogLinearPolicyClass ceInfMDP ceInfPhi B)
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace ceInfMDP
        isDiscountedLinearMDP_ceInf.measurable_φ B)
      α 1 ceInfMeas ceInfFilt where
  isProb := isProbabilityMeasure_ceInfMeas
  f _ _ := ceInfF0
  π _ _ := ceInfPi0
  ξ _ ω := (((), ω), ())
  f_mem _ _ _ := ceInfF0_mem
  π_mem _ _ _ := mem_discountedLogLinearPolicyClass_iff.mpr
    ⟨0, zero_mem_discountedLogLinearParamSet ceInfMDP 2 hB, rfl⟩
  maximizes t ht ω f' hf' π' hπ' := by
    obtain rfl : t = 0 := by omega
    have hnil : List.ofFn (fun _ : Fin 0 ↦ (((), ω), ())) = [] := rfl
    change discountedVACObjective ceInfMDP (Measure.dirac ())
        (discountedLinearQClass ceInfMDP ceInfPhi) α
        (List.ofFn (fun _ : Fin 0 ↦ (((), ω), ()))) f' π' ≤
      discountedVACObjective ceInfMDP (Measure.dirac ())
        (discountedLinearQClass ceInfMDP ceInfPhi) α
        (List.ofFn (fun _ : Fin 0 ↦ (((), ω), ()))) ceInfF0 ceInfPi0
    rw [hnil]
    have hloss_zero : ∀ f₀ π₀, discountedEmpiricalLoss ceInfMDP
        (discountedLinearQClass ceInfMDP ceInfPhi) [] f₀ π₀ = 0 := fun f₀ π₀ ↦ by
      rw [discountedEmpiricalLoss_def, discountedEmpiricalTDLoss_nil]
      have himg : (fun g ↦ discountedEmpiricalTDLoss ceInfMDP [] f₀ g π₀) ''
          discountedLinearQClass ceInfMDP ceInfPhi = {0} := by
        ext y; simp only [Set.mem_image, discountedEmpiricalTDLoss_nil, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨ceInfF0, ceInfF0_mem, hy.symm⟩⟩
      rw [himg, csInf_singleton, sub_self]
    rw [discountedVACObjective_apply, discountedVACObjective_apply, hloss_zero, hloss_zero,
      mul_zero, sub_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ ceInfMDP.one_sub_γ_pos.le
    have hπ_stat := discountedLogLinearPolicyClass_subset_stationaryPolicySpace ceInfMDP
      isDiscountedLinearMDP_ceInf.measurable_φ B hπ'
    have hπ₀_stat : IsStationaryPolicy ceInfPi0 :=
      isStationaryPolicy_discountedLogLinearPolicy (S := Unit) (A := Bool)
        isDiscountedLinearMDP_ceInf.measurable_φ 0
    have hf'_le : ∀ sa, f' sa ≤ 2 := fun sa ↦ by
      have h := (abs_le.mp (abs_le_of_mem_discountedLinearQClass hf' sa)).2
      have hγ : (1 : ℝ) / (1 - ceInfMDP.γ) = 2 := by norm_num [ceInfMDP]
      linarith
    rw [discountedProxyVInit_def, discountedProxyVInit_def, integral_dirac, integral_dirac,
      discountedProxyV_apply, discountedProxyV_apply]
    calc ∑ a : Bool, π' () a * f' ((), a)
        ≤ ∑ a : Bool, π' () a * 2 := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hf'_le ((), a)) (hπ_stat.nonneg () a)
      _ = 2 := by rw [← Finset.sum_mul, hπ_stat.sum_eq_one (), one_mul]
      _ = ∑ a : Bool, ceInfPi0 () a * 2 := by rw [← Finset.sum_mul, hπ₀_stat.sum_eq_one (), one_mul]
      _ = ∑ a : Bool, ceInfPi0 () a * ceInfF0 ((), a) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [ceInfF0_eq_two]
  measurable_ξ t ht := by
    obtain rfl : t = 0 := by omega
    exact (measurable_const.prodMk measurable_id).prodMk measurable_const
  adapted_visitation _ _ _ _ _ := stronglyMeasurable_const
  condExp_ξ t ht g hg_meas hg_bdd := by
    obtain rfl : t = 0 := by omega
    let _ : IsProbabilityMeasure ceInfMeas := isProbabilityMeasure_ceInfMeas
    rw [show (ceInfFilt 0 : MeasurableSpace Bool) = ⊥ from rfl, MeasureTheory.condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    have hμf : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac false) := ⟨by simp⟩
    have hμt : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac true) := ⟨by simp⟩
    have hlhs : ∫ ω : Bool, g (((), ω), ()) ∂ceInfMeas =
        (1 / 2 : ℝ) * g (((), false), ()) + (1 / 2 : ℝ) * g (((), true), ()) := by
      rw [ceInfMeas, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp
    let hπ₀ : IsStationaryPolicy ceInfPi0 :=
      isStationaryPolicy_discountedLogLinearPolicy (S := Unit) (A := Bool)
        isDiscountedLinearMDP_ceInf.measurable_φ 0
    have hcomp : samplerOutputMeasure ceInfMDP (Measure.dirac ()) ceInfPi0 hπ₀ =
        (initStateActionMeasure (Measure.dirac ()) ceInfPi0 hπ₀) ⊗ₘ ceInfMDP.P :=
      ceInf_samplerOutputMeasure hπ₀
    obtain ⟨C, hC⟩ := hg_bdd
    have hint_comp : Integrable g
        ((initStateActionMeasure (Measure.dirac ()) ceInfPi0 hπ₀) ⊗ₘ ceInfMDP.P) :=
      integrable_of_meas_bdd_regret _ hg_meas hC
    have hg_fst : Measurable (fun sa : Unit × Bool ↦ g (sa, ())) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    have hrhs : ∫ x, g x ∂(samplerOutputMeasure ceInfMDP (Measure.dirac ()) ceInfPi0 hπ₀) =
        (1 / 2 : ℝ) * g (((), false), ()) + (1 / 2 : ℝ) * g (((), true), ()) := by
      rw [hcomp, Measure.integral_compProd hint_comp]
      have h_in : (fun sa : Unit × Bool ↦ ∫ s', g (sa, s') ∂(ceInfMDP.P sa)) =
          fun sa ↦ g (sa, ()) := by
        ext sa
        change ∫ s', g (sa, s') ∂(Kernel.const (Unit × Bool) (Measure.dirac ()) sa) = _
        rw [Kernel.const_apply, integral_dirac]
      rw [h_in, integral_initStateActionMeasure (Measure.dirac ()) hπ₀ hg_fst
        ⟨C, fun sa ↦ hC (sa, ())⟩, discountedProxyVInit_def, integral_dirac,
        discountedProxyV_apply, Fintype.sum_bool, ceInfPi0_eval.1, ceInfPi0_eval.2]
      ring
    exact hlhs.trans hrhs.symm

/-- **Errata 4 counterexample to the unshifted-logarithm bound**: on `S = Unit`, `A = Bool`,
`d = 2`, `T = 1`, `γ = 1 / 2`, `ρ = Measure.dirac ()`, for every `C α : ℝ` and
`δ ∈ [Real.log (Fintype.card Bool), 1)`, the unshifted logarithm is nonpositive and there exists a
valid `DiscountedVACRun` whose unshifted-log regret event has measure `0 < 1 - δ`. -/
theorem exists_discounted_linear_unshifted_log_counterexample :
    ∃ (M : DiscountedMDP Unit Bool) (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 2)) (ζ : EuclideanSpace ℝ (Fin 2))
      (μ_vec : Fin 2 → MeasureTheory.SignedMeasure Unit),
      M.γ = 1 / 2 ∧ IsDiscountedLinearMDP M 2 φ ζ μ_vec ∧
      ∀ (C α : ℝ) {δ : ℝ}, Real.log (Fintype.card Bool) ≤ δ → δ < 1 →
        Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) ≤ 0 ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
          (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
            (discountedLogLinearPolicyClass M φ
              ((1 : ℝ) * Real.log (Fintype.card Bool) * (1 - M.γ) / (2 : ℝ)))
            (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M
              (Measurable.of_discrete : Measurable φ)
              ((1 : ℝ) * Real.log (Fintype.card Bool) * (1 - M.γ) / (2 : ℝ)))
            α 1 μ ℱ),
          μ.real {ω | discountedRegret M ρ 1 (fun t ↦ run.π t ω) ≤
            C * (2 : ℝ) * Real.sqrt (1 : ℝ) / (1 - M.γ) ^ 2 *
              Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
                Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / ((2 : ℝ) * (1 - M.γ) ^ 2)))} <
            1 - δ := by
  let B₀ : ℝ := (1 : ℝ) * Real.log (Fintype.card Bool) * (1 - ceInfMDP.γ) / (2 : ℝ)
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_one
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) ceInfMDP.one_sub_γ_pos.le)
      (by norm_num)
  refine ⟨ceInfMDP, Measure.dirac (), inferInstance, ceInfPhi, ceInfZeta, ceInfMuVec,
    rfl, isDiscountedLinearMDP_ceInf, fun C α δ hδ_low hδ1 ↦ ?_⟩
  have hlog2_pos : 0 < Real.log (Fintype.card Bool) := by
    rw [Fintype.card_bool, Nat.cast_ofNat]; exact Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := lt_of_lt_of_le hlog2_pos hδ_low
  have hlog_nonpos : Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hδ0).mpr (by linarith))
  refine ⟨hlog_nonpos, Bool, inferInstance, ceInfMeas, ceInfFilt, ceInfRun hB₀_nn α, ?_⟩
  let _ : IsProbabilityMeasure ceInfMeas := isProbabilityMeasure_ceInfMeas
  let run := ceInfRun hB₀_nn α
  have hI_nn : 0 ≤ Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / ((2 : ℝ) * (1 - ceInfMDP.γ) ^ 2)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hsqrt_zero : Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
      Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / ((2 : ℝ) * (1 - ceInfMDP.γ) ^ 2))) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlog_nonpos hI_nn)
  have hempty : {ω : Bool | discountedRegret ceInfMDP (Measure.dirac ()) 1
      (fun t ↦ run.π t ω) ≤
      C * (2 : ℝ) * Real.sqrt (1 : ℝ) / (1 - ceInfMDP.γ) ^ 2 *
        Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
          Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / ((2 : ℝ) * (1 - ceInfMDP.γ) ^ 2)))} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, hsqrt_zero, mul_zero] at hω
    have hreg_ge : (2 / 3 : ℝ) ≤ discountedRegret ceInfMDP (Measure.dirac ()) 1
        (fun t ↦ run.π t ω) := by
      rw [discountedRegret_def, Finset.sum_range_one]
      exact ceInfMDP_logLinear_regret_ge (run.π_mem 0 zero_lt_one ω)
    linarith
  rw [hempty, measureReal_empty]; linarith

end Counterexample

end Papers.arxiv_2506_22401
