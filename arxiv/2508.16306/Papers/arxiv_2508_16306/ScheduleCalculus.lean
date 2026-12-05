module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16306.ScheduleUtility

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Step-Size Schedule Existence and Telescoping Bounds (`arXiv:2508.16306v1`)

This module establishes the discretization telescoping-coefficient bounds across the exponential,
transition, and constant-step regimes, Intermediate Value Theorem existence of the step-size
schedule `h_k = c min(1, t_k)`, universal upper and lower bounds on `c`, and the uniform
dimension-independent upper bound on `laplacianConstant d` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.twoStepSize`, `Papers.arxiv_2508_16306.telescopingCoeffR`,
  `Papers.arxiv_2508_16306.telescopingCoeffR1`,
  `Papers.arxiv_2508_16306.discretizationCubicWeight_le`,
  `Papers.arxiv_2508_16306.scoreWeight_le`,
  `Papers.arxiv_2508_16306.telescopingCoeffR_sub_le`,
  `Papers.arxiv_2508_16306.telescopingCoeffR1_sub_le`: two-step grid increments and all-regime
  telescoping-coefficient bounds.
* `Papers.arxiv_2508_16306.backwardStep`, `Papers.arxiv_2508_16306.scheduleGrid`,
  `Papers.arxiv_2508_16306.exists_validGrid_stepSchedule`,
  `Papers.arxiv_2508_16306.stepSchedule_upper_bound`,
  `Papers.arxiv_2508_16306.stepSchedule_lower_bound`: backward schedule iteration, IVT existence,
  and two-sided rate bounds.
* `Papers.arxiv_2508_16306.laplacianConstant_le_exp_eighteen`,
  `Papers.arxiv_2508_16306.laplacianConstant_bdd`: uniform bound on `laplacianConstant d`.

## Source correspondence

* `main.tex`, Theorem 3.1 (,
  lines 206–216), Corollary 3.2 (, lines 224–227), Lemma A.15
  (, line 847), and Section A.4 (lines 1090–1133).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2508_16306

private lemma exp_sub_one_ge (u : ℝ) : u ≤ Real.exp u - 1 := by
  linarith [Real.add_one_le_exp u]

private lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  linarith [exp_sub_one_ge u]

/-! ### Two-Step Size and Telescoping Coefficients -/

/-- Two-step grid increment `h'_k = h_k + h_{k-1}`. -/
def twoStepSize (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  stepSize t k + stepSize t (k - 1)

@[simp]
theorem twoStepSize_apply (t : ℕ → ℝ) (k : ℕ) :
    twoStepSize t k = stepSize t k + stepSize t (k - 1) := by
  rfl

/-- Primary telescoping coefficient `(h'_k)^3 e^{h'_k} / (e^{2 h_{k-1}} - 1)` multiplying `R(t_k)`
in the aggregated discretization error bound. -/
def telescopingCoeffR (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) / (Real.exp (2 * stepSize t (k - 1)) - 1)

theorem telescopingCoeffR_def (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR t k =
      twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) /
        (Real.exp (2 * stepSize t (k - 1)) - 1) := by
  rfl

/-- Secondary telescoping coefficient
`((h'_k)^3 e^{h'_k}) / ((e^{2 h_{k-1}} - 1)(1 - e^{-2 t_{k-2}}))` multiplying `R_1(t_k)` in the
aggregated discretization error bound. -/
def telescopingCoeffR1 (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  telescopingCoeffR t k / ouVariance (t (k - 2))

theorem telescopingCoeffR1_def (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR1 t k = telescopingCoeffR t k / ouVariance (t (k - 2)) := by
  rfl

/-- For `2 ≤ k ≤ K + 1`, both `telescopingCoeffR t k` and `telescopingCoeffR1 t k` are strictly
positive. -/
theorem telescopingCoeff_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    0 < telescopingCoeffR t k ∧ 0 < telescopingCoeffR1 t k := by
  have hs1 : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have hs0 : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
  have h2s : 0 < twoStepSize t k := by rw [twoStepSize_apply]; linarith
  have hR : 0 < telescopingCoeffR t k := by
    rw [telescopingCoeffR_def]
    exact div_pos (by positivity) (exp_sub_one_pos (by linarith))
  refine ⟨hR, ?_⟩
  rw [telescopingCoeffR1_def]
  exact div_pos hR (ouVariance_pos (ht.t_pos (by omega)))

/-- Single-step upper bound `telescopingCoeffR t k ≤ 8 * e * (stepSize t k)^2` and variance-scaled
bound `≤ 128 * e * c^2 * (ouVariance (t (k - 2)))^2` for `2 ≤ k ≤ K + 1` and `c ∈ (0, 1 / 2)`. -/
theorem telescopingCoeffR_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    telescopingCoeffR t k ≤ 8 * Real.exp 1 * stepSize t k ^ 2 ∧
      telescopingCoeffR t k ≤ 128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2)) ^ 2 := by
  have hs_pos : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have hs_mono : stepSize t (k - 1) ≤ stepSize t k :=
    stepSize_mono ht hsched (by omega) (by omega) hkK
  have hs_le_c : stepSize t k ≤ c := stepSize_le_rate ht hsched (by omega) hkK
  have h2s_le : twoStepSize t k ≤ 2 * stepSize t k := by rw [twoStepSize_apply]; linarith
  have h2s_pos : 0 < twoStepSize t k := by
    rw [twoStepSize_apply]
    linarith [ht.stepSize_pos (k := k - 1) (by omega) (by omega)]
  have h2s_lt1 : twoStepSize t k ≤ 1 := by linarith [hc.2]
  have hden_ge : stepSize t k ≤ Real.exp (2 * stepSize t (k - 1)) - 1 := by
    have h1 := exp_sub_one_ge (2 * stepSize t (k - 1))
    have h2 := stepSize_le_two_mul_pred ht hsched hc hk2 hkK
    linarith
  have hnum_le : twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) ≤
      8 * Real.exp 1 * stepSize t k ^ 3 := by
    have hpow : twoStepSize t k ^ 3 ≤ (2 * stepSize t k) ^ 3 :=
      pow_le_pow_left₀ h2s_pos.le h2s_le 3
    have hexp : Real.exp (twoStepSize t k) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_lt1
    calc twoStepSize t k ^ 3 * Real.exp (twoStepSize t k)
        ≤ (2 * stepSize t k) ^ 3 * Real.exp 1 :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = 8 * Real.exp 1 * stepSize t k ^ 3 := by ring
  have hfirst : telescopingCoeffR t k ≤ 8 * Real.exp 1 * stepSize t k ^ 2 := by
    rw [telescopingCoeffR_def]
    calc twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) / (Real.exp (2 * stepSize t (k - 1)) - 1)
        ≤ (8 * Real.exp 1 * stepSize t k ^ 3) / stepSize t k :=
          div_le_div₀ (by positivity) hnum_le hs_pos hden_ge
      _ = 8 * Real.exp 1 * stepSize t k ^ 2 := by
          field_simp [hs_pos.ne']
  refine ⟨hfirst, ?_⟩
  have hvar := stepSize_le_four_mul_ouVariance_sub_two ht hsched hc hk2 hkK
  have hsq : stepSize t k ^ 2 ≤ (4 * c * ouVariance (t (k - 2))) ^ 2 :=
    pow_le_pow_left₀ hs_pos.le hvar 2
  calc telescopingCoeffR t k ≤ 8 * Real.exp 1 * stepSize t k ^ 2 := hfirst
    _ ≤ 8 * Real.exp 1 * (4 * c * ouVariance (t (k - 2))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2)) ^ 2 := by ring

/-- Single-step cubic discretization weight bound
`((h'_k)^3 e^{h'_k} (e^{h'_k} - 1)) / ((e^{2 h_{k-1}} - 1) (1 - e^{-2 t_{k-2}})^3) ≤ 2048 e c^3`
for all `2 ≤ k ≤ K + 1` when `c ∈ (0, 1 / 2)`. -/
theorem discretizationCubicWeight_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1) /
        ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) ≤
      2048 * Real.exp 1 * c ^ 3 := by
  have hs_pos : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have hs_mono : stepSize t (k - 1) ≤ stepSize t k :=
    stepSize_mono ht hsched (by omega) (by omega) hkK
  have hs_le_c : stepSize t k ≤ c := stepSize_le_rate ht hsched (by omega) hkK
  have h2s_pos : 0 < twoStepSize t k := by
    rw [twoStepSize_apply]
    linarith [ht.stepSize_pos (k := k - 1) (by omega) (by omega)]
  have h2s_le : twoStepSize t k ≤ 2 * stepSize t k := by rw [twoStepSize_apply]; linarith
  have h2s_le1 : twoStepSize t k ≤ 1 := by linarith [hc.2]
  have hexp_m1 : Real.exp (twoStepSize t k) - 1 ≤ 4 * stepSize t k := by
    have := exp_sub_one_le_two_mul h2s_pos.le h2s_le1
    linarith
  have hR := (telescopingCoeffR_le ht hsched hc hk2 hkK).1
  have hvar_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos (ht.t_pos (by omega))
  have hvar := stepSize_le_four_mul_ouVariance_sub_two ht hsched hc hk2 hkK
  have hrew : twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
        (Real.exp (twoStepSize t k) - 1) /
        ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) =
      (telescopingCoeffR t k * (Real.exp (twoStepSize t k) - 1)) / ouVariance (t (k - 2)) ^ 3 := by
    rw [telescopingCoeffR_def, div_mul_eq_mul_div, div_div]
  rw [hrew]
  have hprod : telescopingCoeffR t k * (Real.exp (twoStepSize t k) - 1) ≤
      32 * Real.exp 1 * stepSize t k ^ 3 := by
    have hR_pos := (telescopingCoeff_pos ht hk2 hkK).1
    calc telescopingCoeffR t k * (Real.exp (twoStepSize t k) - 1)
        ≤ (8 * Real.exp 1 * stepSize t k ^ 2) * (4 * stepSize t k) :=
          mul_le_mul hR hexp_m1 (exp_sub_one_pos h2s_pos).le (by positivity)
      _ = 32 * Real.exp 1 * stepSize t k ^ 3 := by ring
  calc (telescopingCoeffR t k * (Real.exp (twoStepSize t k) - 1)) / ouVariance (t (k - 2)) ^ 3
      ≤ (32 * Real.exp 1 * stepSize t k ^ 3) / ouVariance (t (k - 2)) ^ 3 :=
        div_le_div_of_nonneg_right hprod (by positivity)
    _ ≤ (32 * Real.exp 1 * (4 * c * ouVariance (t (k - 2))) ^ 3) / ouVariance (t (k - 2)) ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hvar 3) (by positivity)
    _ = 2048 * Real.exp 1 * c ^ 3 := by
        field_simp [hvar_pos.ne']
        ring

/-- Score-estimation weight bound
`(e^{-2 h_{k-1}} / (1 - e^{-2 h_{k-1}})) (e^{h'_k} - 1)^2 ≤ 16 * stepSize t k` for all
`2 ≤ k ≤ K + 1` when `c ∈ (0, 1 / 2)`. -/
theorem scoreWeight_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
        (Real.exp (twoStepSize t k) - 1) ^ 2 ≤
      16 * stepSize t k := by
  have hs_pos : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have hs0_pos : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
  have hs_mono : stepSize t (k - 1) ≤ stepSize t k :=
    stepSize_mono ht hsched (by omega) (by omega) hkK
  have hs_le_c : stepSize t k ≤ c := stepSize_le_rate ht hsched (by omega) hkK
  have h2s_pos : 0 < twoStepSize t k := by rw [twoStepSize_apply]; linarith
  have h2s_le : twoStepSize t k ≤ 2 * stepSize t k := by rw [twoStepSize_apply]; linarith
  have hexp_m1 : Real.exp (twoStepSize t k) - 1 ≤ 4 * stepSize t k := by
    have := exp_sub_one_le_two_mul h2s_pos.le (by linarith [hc.2])
    linarith
  have hratio : Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) =
      1 / (Real.exp (2 * stepSize t (k - 1)) - 1) := by
    rw [ouVariance_def]
    have hd1 : 0 < 1 - Real.exp (-2 * stepSize t (k - 1)) := by
      rw [show (-2 : ℝ) * stepSize t (k - 1) = -(2 * stepSize t (k - 1)) by ring]
      exact one_sub_exp_neg_pos (by linarith)
    have hd2 : 0 < Real.exp (2 * stepSize t (k - 1)) - 1 := exp_sub_one_pos (by linarith)
    rw [div_eq_div_iff hd1.ne' hd2.ne']
    have hprod : Real.exp (-2 * stepSize t (k - 1)) * Real.exp (2 * stepSize t (k - 1)) = 1 := by
      rw [← Real.exp_add]
      have h0 : -2 * stepSize t (k - 1) + 2 * stepSize t (k - 1) = 0 := by ring
      rw [h0, Real.exp_zero]
    linarith
  have hden_ge : stepSize t k ≤ Real.exp (2 * stepSize t (k - 1)) - 1 := by
    have h1 := exp_sub_one_ge (2 * stepSize t (k - 1))
    have h2 := stepSize_le_two_mul_pred ht hsched hc hk2 hkK
    linarith
  rw [hratio, one_div_mul_eq_div]
  calc (Real.exp (twoStepSize t k) - 1) ^ 2 / (Real.exp (2 * stepSize t (k - 1)) - 1)
      ≤ (4 * stepSize t k) ^ 2 / stepSize t k := by
        refine div_le_div₀ (by positivity) ?_ hs_pos hden_ge
        exact pow_le_pow_left₀ (exp_sub_one_pos h2s_pos).le hexp_m1 2
    _ = 16 * stepSize t k := by field_simp [hs_pos.ne']; ring

/-- In the exponential regime `t (k + 2) ≤ 1`, the telescoping differences coincide with
`utilityF2` and `utilityG2` evaluated at `stepSize t (k + 2)` and `(1 - c)^2 * stepSize t (k + 2)`,
yielding explicit `O(c h_{k+2}^2)` bounds. -/
theorem telescopingCoeff_sub_le_of_le_one {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) (ht1 : t (k + 2) ≤ 1) :
    (0 ≤ telescopingCoeffR t (k + 2) - telescopingCoeffR t k ∧
      telescopingCoeffR t (k + 2) - telescopingCoeffR t k ≤
        80 * Real.exp 2 * c * stepSize t (k + 2) ^ 2) ∧
    (0 ≤ telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k ∧
      telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k ≤
        80 * Real.exp 2 * (c / ouVariance (t k)) * stepSize t (k + 2) ^ 2) := by
  have hc0 := hc.1
  have hc1 := hc.2
  have hp2 := stepSize_and_pred_of_le_one hsched (k := k + 2) (by omega) hkK ht1
  have ht_k1 : t (k + 1) ≤ 1 := (ht.le_of_le (by omega) hkK).trans ht1
  have hp1 := stepSize_and_pred_of_le_one hsched (k := k + 1) (by omega) (by omega) ht_k1
  have ht_k0 : t k ≤ 1 := (ht.le_of_le (by omega) hkK).trans ht1
  have hp0 := stepSize_and_pred_of_le_one hsched (k := k) (by omega) (by omega) ht_k0
  have ht_km1 : t (k - 1) ≤ 1 := (ht.le_of_le (by omega) hkK).trans ht1
  have hpm1 := stepSize_and_pred_of_le_one hsched (k := k - 1) (by omega) (by omega) ht_km1
  set x := stepSize t (k + 2)
  have hx_mem : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.stepSize_pos (by omega) hkK, ?_⟩
    exact (stepSize_le_rate ht hsched (by omega) hkK).trans_lt (by linarith)
  have h_hk1 : stepSize t (k + 1) = (1 - c) * x := by
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hp1.1, ← hidx, hp2.2, hp2.1]
    ring
  have h_hk : stepSize t k = (1 - c) ^ 2 * x := by
    have hidx1 : k + 1 - 1 = k := by omega
    have hidx2 : k + 2 - 1 = k + 1 := by omega
    rw [hp0.1, ← hidx1, hp1.2, ← hidx2, hp2.2, hp2.1]
    ring
  have h_hkm1 : stepSize t (k - 1) = (1 - c) * ((1 - c) ^ 2 * x) := by
    rw [hpm1.1, hp0.2, show c * ((1 - c) * t k) = (1 - c) * (c * t k) by ring, ← hp0.1, h_hk]
  have h_tk : t k = ((1 - c) ^ 2 / c) * x := by
    have hidx1 : k + 1 - 1 = k := by omega
    have hidx2 : k + 2 - 1 = k + 1 := by omega
    rw [← hidx1, hp1.2, ← hidx2, hp2.2]
    have hx_eq : x = c * t (k + 2) := hp2.1
    rw [hx_eq]
    field_simp [hc0.ne']
  have h_tkm2 : t (k - 2) = ((1 - c) ^ 2 / c) * ((1 - c) ^ 2 * x) := by
    have hidx : k - 1 - 1 = k - 2 := by omega
    rw [← hidx, hpm1.2, hp0.2, h_tk]
    ring
  have hR_k2 : telescopingCoeffR t (k + 2) = utilityF2 c x := by
    rw [telescopingCoeffR_def, utilityF2_def, twoStepSize_apply]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx, h_hk1]
    have hsum : x + (1 - c) * x = (2 - c) * x := by ring
    have hmul : 2 * ((1 - c) * x) = 2 * (1 - c) * x := by ring
    rw [hsum, hmul]
    ring
  have hR_k : telescopingCoeffR t k = utilityF2 c ((1 - c) ^ 2 * x) := by
    rw [telescopingCoeffR_def, utilityF2_def, twoStepSize_apply, h_hk, h_hkm1]
    have hsum : (1 - c) ^ 2 * x + (1 - c) * ((1 - c) ^ 2 * x) =
        (2 - c) * ((1 - c) ^ 2 * x) := by ring
    have hmul : 2 * ((1 - c) * ((1 - c) ^ 2 * x)) = 2 * (1 - c) * ((1 - c) ^ 2 * x) := by ring
    rw [hsum, hmul]
    ring
  have hR1_k2 : telescopingCoeffR1 t (k + 2) = utilityG2 c x := by
    have hidx : k + 2 - 2 = k := by omega
    rw [telescopingCoeffR1_def, hidx, hR_k2, utilityG2_def, ouVariance_def, h_tk,
      show (-2 : ℝ) * (((1 - c) ^ 2 / c) * x) = -2 * ((1 - c) ^ 2 / c) * x by ring]
  have hR1_k : telescopingCoeffR1 t k = utilityG2 c ((1 - c) ^ 2 * x) := by
    rw [telescopingCoeffR1_def, hR_k, utilityG2_def, ouVariance_def, h_tkm2,
      show (-2 : ℝ) * (((1 - c) ^ 2 / c) * ((1 - c) ^ 2 * x)) =
        -2 * ((1 - c) ^ 2 / c) * ((1 - c) ^ 2 * x) by ring]
  have hmain := utility_two_bounds_explicit hc hx_mem
  have hou_eq : 1 - Real.exp (-2 * ((1 - c) ^ 2 / c) * x) = ouVariance (t k) := by
    rw [ouVariance_def, h_tk,
      show (-2 : ℝ) * ((1 - c) ^ 2 / c) * x = -2 * (((1 - c) ^ 2 / c) * x) by ring]
  rw [hR_k2, hR_k, hR1_k2, hR1_k, ← hou_eq]
  exact hmain

/-- In the pure constant-step regime `1 ≤ t (k - 1)`, the primary telescoping difference vanishes
identically and the secondary telescoping difference is nonpositive. -/
theorem telescopingCoeff_sub_of_one_le_pred {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) (ht1 : 1 ≤ t (k - 1)) :
    telescopingCoeffR t (k + 2) - telescopingCoeffR t k = 0 ∧
      telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k ≤ 0 := by
  have hs_m1 : stepSize t (k - 1) = c :=
    (stepSize_and_pred_of_one_le hsched (k := k - 1) (by omega) (by omega) ht1).1
  have hs_0 : stepSize t k = c :=
    (stepSize_and_pred_of_one_le hsched (k := k) (by omega) (by omega)
      (ht1.trans (ht.le_of_le (i := k - 1) (j := k) (by omega) (by omega)))).1
  have hs_1 : stepSize t (k + 1) = c :=
    (stepSize_and_pred_of_one_le hsched (k := k + 1) (by omega) (by omega)
      (ht1.trans (ht.le_of_le (i := k - 1) (j := k + 1) (by omega) (by omega)))).1
  have hs_2 : stepSize t (k + 2) = c :=
    (stepSize_and_pred_of_one_le hsched (k := k + 2) (by omega) hkK
      (ht1.trans (ht.le_of_le (i := k - 1) (j := k + 2) (by omega) hkK))).1
  have hR_eq : telescopingCoeffR t (k + 2) = telescopingCoeffR t k := by
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [telescopingCoeffR_def, telescopingCoeffR_def, twoStepSize_apply, twoStepSize_apply,
      hidx, hs_2, hs_1, hs_0, hs_m1]
  refine ⟨sub_eq_zero.mpr hR_eq, ?_⟩
  have hidx2 : k + 2 - 2 = k := by omega
  rw [telescopingCoeffR1_def, telescopingCoeffR1_def, hidx2, hR_eq]
  have hR_pos := (telescopingCoeff_pos ht hk2 (by omega)).1
  have hw0 : 0 < ouVariance (t (k - 2)) := ouVariance_pos (ht.t_pos (by omega))
  have hw_le : ouVariance (t (k - 2)) ≤ ouVariance (t k) := by
    rw [ouVariance_def, ouVariance_def]
    have hlt := ht.le_of_le (i := k - 2) (j := k) (by omega) (by omega)
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * t k ≤ -2 * t (k - 2))]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_left hR_pos.le hw0 hw_le)

/-- Any finite set of grid indices in the transition window `t k ≤ 1 < t (k + 2)` has cardinality
at most `2`. -/
theorem card_transition_indices_le_two {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ}
    (ht : IsValidGrid t K δ T) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k + 2 ≤ K + 1 ∧ t k ≤ 1 ∧ 1 < t (k + 2)) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m := S.min' hne
    have hm_mem : m ∈ S := S.min'_mem hne
    have hm_gt : 1 < t (m + 2) := (hS m hm_mem).2.2
    have hsub : S ⊆ {m, m + 1} := by
      intro k hk
      have hmk : m ≤ k := S.min'_le k hk
      have hk_props := hS k hk
      have hk_lt : k < m + 2 := by
        by_contra! hge
        have htle : t (m + 2) ≤ t k := ht.le_of_le hge (by omega)
        linarith [hk_props.2.1]
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Whenever `1 < t (k + 2)` (covering both the transition steps `t k ≤ 1 < t (k + 2)` and the
large-time steps `1 < t k`), the cancellation of the leading `4 c^2` terms bounds both telescoping
differences by `O(c^3)`. -/
theorem telescopingCoeff_sub_le_of_one_lt {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) (ht1 : 1 < t (k + 2)) :
    telescopingCoeffR t (k + 2) - telescopingCoeffR t k ≤ 100 * Real.exp 1 * c ^ 3 ∧
      telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k ≤
        100 * Real.exp 1 * c ^ 3 / ouVariance (t k) ∧
      1 / 3 ≤ ouVariance (t k) := by
  have hc0 := hc.1
  have hc1 := hc.2
  have hp2 := stepSize_and_pred_of_one_le hsched (k := k + 2) (by omega) hkK ht1.le
  have htk1_gt : 1 - c < t (k + 1) := by
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [← hidx, hp2.2]
    linarith
  have hhk1_ge : c * (1 - c) ≤ stepSize t (k + 1) := by
    rw [(isStepSchedule_iff t K c).mp hsched (k + 1) (by omega) (by omega)]
    refine mul_le_mul_of_nonneg_left (le_min (by linarith) htk1_gt.le) hc0.le
  have htk_gt : (1 - c) ^ 2 < t k := by
    have h1 := one_sub_mul_t_le_pred ht hsched (k := k + 1) (by omega) (by omega)
    have hidx : k + 1 - 1 = k := by omega
    rw [hidx] at h1
    have hpos : 0 < 1 - c := by linarith
    nlinarith
  have hhk_ge : c * (1 - c) ^ 2 ≤ stepSize t k := by
    rw [(isStepSchedule_iff t K c).mp hsched k (by omega) (by omega)]
    have hsq_le1 : (1 - c) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_mul_of_nonneg_left (le_min hsq_le1 htk_gt.le) hc0.le
  have hhkm1_ge : c * (1 - c) ^ 3 ≤ stepSize t (k - 1) := by
    have h1 := one_sub_mul_stepSize_le_pred ht hsched (by linarith) hk2 (by omega)
    have hpos : 0 ≤ 1 - c := by linarith
    calc c * (1 - c) ^ 3 = (1 - c) * (c * (1 - c) ^ 2) := by ring
      _ ≤ (1 - c) * stepSize t k := mul_le_mul_of_nonneg_left hhk_ge hpos
      _ ≤ stepSize t (k - 1) := h1
  set u1 := twoStepSize t (k + 2)
  set u0 := twoStepSize t k
  set v1 := stepSize t (k + 1)
  set v0 := stepSize t (k - 1)
  have hu0_pos : 0 < u0 := by
    dsimp only [u0]
    rw [twoStepSize_apply]
    linarith [ht.stepSize_pos (k := k) (by omega) (by omega),
      ht.stepSize_pos (k := k - 1) (by omega) (by omega)]
  have hu0_le_u1 : u0 ≤ u1 := by
    simp only [u0, u1, twoStepSize_apply]
    exact add_le_add (stepSize_mono ht hsched (by omega) (by omega) hkK)
      (stepSize_mono ht hsched (by omega) (by omega) (by omega))
  have hu1_le_2c : u1 ≤ 2 * c := by
    simp only [u1, twoStepSize_apply]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx]
    linarith [stepSize_le_rate ht hsched (k := k + 2) (by omega) hkK,
      stepSize_le_rate ht hsched (k := k + 1) (by omega) (by omega)]
  have hu_diff : u1 - u0 ≤ 5 * c ^ 2 := by
    have hu0_ge : 2 * c - 5 * c ^ 2 ≤ u0 := by
      simp only [u0, twoStepSize_apply]
      have hpoly : c * (1 - c) ^ 2 + c * (1 - c) ^ 3 = 2 * c - 5 * c ^ 2 + 4 * c ^ 3 - c ^ 4 := by
        ring
      have hc4 : 0 ≤ 4 * c ^ 3 - c ^ 4 := by
        have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc0.le 3
        have h1 : c ^ 4 ≤ c ^ 3 := by nlinarith
        linarith
      linarith
    linarith
  have hv0_pos : 0 < v0 := ht.stepSize_pos (by omega) (by omega)
  have hv0_le_v1 : v0 ≤ v1 := stepSize_mono ht hsched (by omega) (by omega) (by omega)
  have hD0_pos : 0 < Real.exp (2 * v0) - 1 := exp_sub_one_pos (by linarith)
  have hD1_ge_c : c ≤ Real.exp (2 * v1) - 1 := by
    have h1 := exp_sub_one_ge (2 * v1)
    nlinarith
  have hD_mono : Real.exp (2 * v0) - 1 ≤ Real.exp (2 * v1) - 1 := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * v0 ≤ 2 * v1)]
  have hnum_diff : u1 ^ 3 * Real.exp u1 - u0 ^ 3 * Real.exp u0 ≤
      20 * Real.exp 1 * c ^ 2 * (u1 - u0) := by
    have hexp_u1 : Real.exp u1 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hexp_u0 : Real.exp u0 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hcube : u1 ^ 3 - u0 ^ 3 ≤ 12 * c ^ 2 * (u1 - u0) := by
      have hid : u1 ^ 3 - u0 ^ 3 = (u1 - u0) * (u1 ^ 2 + u1 * u0 + u0 ^ 2) := by ring
      rw [hid, mul_comm (12 * c ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu0_le_u1)
      have hu1_sq : u1 ^ 2 ≤ 4 * c ^ 2 := by nlinarith
      have hu0_sq : u0 ^ 2 ≤ 4 * c ^ 2 := by nlinarith
      have hu_prod : u1 * u0 ≤ 4 * c ^ 2 := by nlinarith
      linarith
    have hexp_diff : Real.exp u1 - Real.exp u0 ≤ 2 * Real.exp 1 * (u1 - u0) := by
      have hid : Real.exp u1 - Real.exp u0 = Real.exp u0 * (Real.exp (u1 - u0) - 1) := by
        rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
      rw [hid]
      have h2 := exp_sub_one_le_two_mul (u := u1 - u0) (by linarith) (by linarith)
      calc Real.exp u0 * (Real.exp (u1 - u0) - 1)
          ≤ Real.exp 1 * (2 * (u1 - u0)) :=
            mul_le_mul hexp_u0 h2
              (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hu0_le_u1)))
              (Real.exp_pos 1).le
        _ = 2 * Real.exp 1 * (u1 - u0) := by ring
    have hu0_cube : u0 ^ 3 ≤ 4 * c ^ 2 := by
      have hu0_le_2c : u0 ≤ 2 * c := hu0_le_u1.trans hu1_le_2c
      have hu0_le1 : u0 ≤ 1 := by linarith
      have : u0 ^ 3 ≤ u0 ^ 2 := by nlinarith
      have : u0 ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ hu0_pos.le hu0_le_2c 2
      linarith
    have hsplit : u1 ^ 3 * Real.exp u1 - u0 ^ 3 * Real.exp u0 =
        (u1 ^ 3 - u0 ^ 3) * Real.exp u1 + u0 ^ 3 * (Real.exp u1 - Real.exp u0) := by ring
    rw [hsplit]
    have hp1 : (u1 ^ 3 - u0 ^ 3) * Real.exp u1 ≤ 12 * Real.exp 1 * c ^ 2 * (u1 - u0) := by
      have hnn : 0 ≤ u1 ^ 3 - u0 ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hu0_pos.le hu0_le_u1 3)
      calc (u1 ^ 3 - u0 ^ 3) * Real.exp u1
          ≤ (12 * c ^ 2 * (u1 - u0)) * Real.exp 1 :=
            mul_le_mul hcube hexp_u1 (Real.exp_pos _).le (by positivity)
        _ = 12 * Real.exp 1 * c ^ 2 * (u1 - u0) := by ring
    have hp2' : u0 ^ 3 * (Real.exp u1 - Real.exp u0) ≤ 8 * Real.exp 1 * c ^ 2 * (u1 - u0) := by
      calc u0 ^ 3 * (Real.exp u1 - Real.exp u0)
          ≤ (4 * c ^ 2) * (2 * Real.exp 1 * (u1 - u0)) :=
            mul_le_mul hu0_cube hexp_diff
              (sub_nonneg.mpr (Real.exp_le_exp.mpr hu0_le_u1)) (by positivity)
        _ = 8 * Real.exp 1 * c ^ 2 * (u1 - u0) := by ring
    linarith
  have hR_bound : telescopingCoeffR t (k + 2) - telescopingCoeffR t k ≤
      100 * Real.exp 1 * c ^ 3 := by
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [telescopingCoeffR_def, telescopingCoeffR_def, hidx]
    change u1 ^ 3 * Real.exp u1 / (Real.exp (2 * v1) - 1) -
        u0 ^ 3 * Real.exp u0 / (Real.exp (2 * v0) - 1) ≤ 100 * Real.exp 1 * c ^ 3
    have hsub_le : u0 ^ 3 * Real.exp u0 / (Real.exp (2 * v1) - 1) ≤
        u0 ^ 3 * Real.exp u0 / (Real.exp (2 * v0) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hD0_pos hD_mono
    calc u1 ^ 3 * Real.exp u1 / (Real.exp (2 * v1) - 1) -
          u0 ^ 3 * Real.exp u0 / (Real.exp (2 * v0) - 1)
        ≤ (u1 ^ 3 * Real.exp u1 - u0 ^ 3 * Real.exp u0) / (Real.exp (2 * v1) - 1) := by
          rw [sub_div]
          linarith
      _ ≤ (20 * Real.exp 1 * c ^ 2 * (5 * c ^ 2)) / c := by
          refine div_le_div₀ (by positivity) ?_ hc0 hD1_ge_c
          calc u1 ^ 3 * Real.exp u1 - u0 ^ 3 * Real.exp u0
              ≤ 20 * Real.exp 1 * c ^ 2 * (u1 - u0) := hnum_diff
            _ ≤ 20 * Real.exp 1 * c ^ 2 * (5 * c ^ 2) :=
                mul_le_mul_of_nonneg_left hu_diff (by positivity)
      _ = 100 * Real.exp 1 * c ^ 3 := by field_simp [hc0.ne']; ring
  have hou_ge : 1 / 3 ≤ ouVariance (t k) := by
    rw [ouVariance_def]
    have htk_quarter : 1 / 4 < t k := by
      have : 1 / 4 < (1 - c) ^ 2 := by nlinarith
      linarith
    have hexp_ge : 3 / 2 ≤ Real.exp (2 * t k) := by
      have := Real.add_one_le_exp (2 * t k)
      linarith
    have hexp_le : Real.exp (-2 * t k) ≤ 2 / 3 := by
      rw [show -2 * t k = -(2 * t k) by ring, Real.exp_neg]
      calc (Real.exp (2 * t k))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
        _ = 2 / 3 := by norm_num
    linarith
  refine ⟨hR_bound, ?_, hou_ge⟩
  have hidx2 : k + 2 - 2 = k := by omega
  rw [telescopingCoeffR1_def, telescopingCoeffR1_def, hidx2]
  have hw0_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos (ht.t_pos (by omega))
  have hw1_pos : 0 < ouVariance (t k) := by linarith
  have hw_mono : ouVariance (t (k - 2)) ≤ ouVariance (t k) := by
    rw [ouVariance_def, ouVariance_def]
    have hlt := ht.le_of_le (i := k - 2) (j := k) (by omega) (by omega)
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * t k ≤ -2 * t (k - 2))]
  have hQ0_pos := (telescopingCoeff_pos ht hk2 (by omega)).1
  have hdiv_le : telescopingCoeffR t k / ouVariance (t k) ≤
      telescopingCoeffR t k / ouVariance (t (k - 2)) :=
    div_le_div_of_nonneg_left hQ0_pos.le hw0_pos hw_mono
  calc telescopingCoeffR t (k + 2) / ouVariance (t k) -
        telescopingCoeffR t k / ouVariance (t (k - 2))
      ≤ (telescopingCoeffR t (k + 2) - telescopingCoeffR t k) / ouVariance (t k) := by
        rw [sub_div]
        linarith
    _ ≤ (100 * Real.exp 1 * c ^ 3) / ouVariance (t k) :=
        div_le_div_of_nonneg_right hR_bound hw1_pos.le

/-- Unified all-regime upper bound on the primary telescoping difference across every
`2 ≤ k` with `k + 2 ≤ K + 1` when `c ∈ (0, 1 / 2)`. -/
theorem telescopingCoeffR_sub_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) :
    telescopingCoeffR t (k + 2) - telescopingCoeffR t k ≤
      1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by
  rcases le_or_gt (t (k + 2)) 1 with hle | hgt
  · have h1 := (telescopingCoeff_sub_le_of_le_one ht hsched hc hk2 hkK hle).1.2
    have hvar := stepSize_le_four_mul_ouVariance_sub_two ht hsched hc (k := k + 2) (by omega) hkK
    have hidx : k + 2 - 2 = k := by omega
    rw [hidx] at hvar
    have hs_pos : 0 < stepSize t (k + 2) := ht.stepSize_pos (by omega) hkK
    calc telescopingCoeffR t (k + 2) - telescopingCoeffR t k
        ≤ 80 * Real.exp 2 * c * stepSize t (k + 2) ^ 2 := h1
      _ ≤ 80 * Real.exp 2 * c * (4 * c * ouVariance (t k)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hvar 2) ?_
          exact mul_nonneg (by positivity) hc.1.le
      _ = 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by ring
  · obtain ⟨h1, _, hou⟩ := telescopingCoeff_sub_le_of_one_lt ht hsched hc hk2 hkK hgt
    have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg hc.1.le 3
    have hou_nn : 0 ≤ ouVariance (t k) := by linarith
    have hsq : 1 ≤ 9 * ouVariance (t k) ^ 2 := by nlinarith
    calc telescopingCoeffR t (k + 2) - telescopingCoeffR t k
        ≤ 100 * Real.exp 1 * c ^ 3 := h1
      _ = (100 * Real.exp 1 * c ^ 3) * 1 := (mul_one _).symm
      _ ≤ (100 * Real.exp 2 * c ^ 3) * (9 * ouVariance (t k) ^ 2) := by
          have h100 : 100 * Real.exp 1 * c ^ 3 ≤ 100 * Real.exp 2 * c ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hc3_nn
          exact mul_le_mul h100 hsq zero_le_one (by positivity)
      _ ≤ 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by
          have hterm : 0 ≤ Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by positivity
          linarith

/-- Unified all-regime upper bound on the secondary telescoping difference across every
`2 ≤ k` with `k + 2 ≤ K + 1` when `c ∈ (0, 1 / 2)`. -/
theorem telescopingCoeffR1_sub_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) :
    telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k ≤
      1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) := by
  rcases le_or_gt (t (k + 2)) 1 with hle | hgt
  · have h1 := (telescopingCoeff_sub_le_of_le_one ht hsched hc hk2 hkK hle).2.2
    have hvar := stepSize_le_four_mul_ouVariance_sub_two ht hsched hc (k := k + 2) (by omega) hkK
    have hidx : k + 2 - 2 = k := by omega
    rw [hidx] at hvar
    have hs_pos : 0 < stepSize t (k + 2) := ht.stepSize_pos (by omega) hkK
    have hou_pos : 0 < ouVariance (t k) := ouVariance_pos (ht.t_pos (by omega))
    calc telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k
        ≤ 80 * Real.exp 2 * (c / ouVariance (t k)) * stepSize t (k + 2) ^ 2 := h1
      _ ≤ 80 * Real.exp 2 * (c / ouVariance (t k)) * (4 * c * ouVariance (t k)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hvar 2) ?_
          exact mul_nonneg (by positivity) (div_nonneg hc.1.le hou_pos.le)
      _ = 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) := by
          field_simp [hou_pos.ne']; ring
  · obtain ⟨_, h1, hou⟩ := telescopingCoeff_sub_le_of_one_lt ht hsched hc hk2 hkK hgt
    have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg hc.1.le 3
    have hou_pos : 0 < ouVariance (t k) := by linarith
    have hinv_le : 1 / ouVariance (t k) ≤ 9 * ouVariance (t k) := by
      rw [div_le_iff₀ hou_pos]
      nlinarith
    calc telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k
        ≤ 100 * Real.exp 1 * c ^ 3 / ouVariance (t k) := h1
      _ = 100 * Real.exp 1 * c ^ 3 * (1 / ouVariance (t k)) := by ring
      _ ≤ 100 * Real.exp 2 * c ^ 3 * (9 * ouVariance (t k)) := by
          have h100 : 100 * Real.exp 1 * c ^ 3 ≤ 100 * Real.exp 2 * c ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hc3_nn
          exact mul_le_mul h100 hinv_le (div_nonneg zero_le_one hou_pos.le) (by positivity)
      _ ≤ 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) := by
          have hterm : 0 ≤ Real.exp 2 * c ^ 3 * ouVariance (t k) := by positivity
          linarith

/-! ### Backward Step Map, Schedule Existence via IVT, and Universal Bounds on `c` -/

/-- One-step backward grid map `u ↦ u - c min(1, u)` solving `t_k - t_{k-1} = c min(1, t_k)`. -/
def backwardStep (c u : ℝ) : ℝ :=
  u - c * min 1 u

@[simp]
theorem backwardStep_apply (c u : ℝ) : backwardStep c u = u - c * min 1 u := by
  rfl

/-- Backward-constructed discretization grid `t_j = (backwardStep c)^{[K + 1 - j]}(T)` for
`j ≤ K + 1` initialized at `t_{K+1} = T`. -/
def scheduleGrid (T c : ℝ) (K j : ℕ) : ℝ :=
  (backwardStep c)^[K + 1 - j] T

theorem scheduleGrid_def (T c : ℝ) (K j : ℕ) :
    scheduleGrid T c K j = (backwardStep c)^[K + 1 - j] T := by
  rfl

@[simp]
theorem scheduleGrid_last (T c : ℝ) (K : ℕ) : scheduleGrid T c K (K + 1) = T := by
  simp [scheduleGrid]

@[simp]
theorem scheduleGrid_zero_index (T c : ℝ) (K : ℕ) :
    scheduleGrid T c K 0 = (backwardStep c)^[K + 1] T := by
  simp [scheduleGrid]

theorem scheduleGrid_pred (T c : ℝ) (K : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    scheduleGrid T c K (k - 1) = backwardStep c (scheduleGrid T c K k) := by
  have hsub : K + 1 - (k - 1) = (K + 1 - k) + 1 := by omega
  rw [scheduleGrid, scheduleGrid, hsub, Function.iterate_succ_apply']

/-- For `c ∈ [0, 1)`, `backwardStep c` is strictly increasing on `ℝ`. -/
theorem strictMono_backwardStep {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    StrictMono (backwardStep c) := by
  intro u v huv
  simp only [backwardStep_apply]
  have hmin_diff : min 1 v - min 1 u ≤ v - u := by
    rcases le_total 1 u with hu | hu
    · rw [min_eq_left (hu.trans huv.le), min_eq_left hu]
      linarith
    · rcases le_total 1 v with hv | hv
      · rw [min_eq_left hv, min_eq_right hu]
        linarith
      · rw [min_eq_right hv, min_eq_right hu]
  have hmin_nonneg : 0 ≤ min 1 v - min 1 u :=
    sub_nonneg.mpr (min_le_min_left 1 huv.le)
  have hmul : c * (min 1 v - min 1 u) < v - u := by
    calc c * (min 1 v - min 1 u) ≤ c * (v - u) := mul_le_mul_of_nonneg_left hmin_diff hc0
      _ < 1 * (v - u) := mul_lt_mul_of_pos_right hc1 (sub_pos.mpr huv)
      _ = v - u := one_mul _
  linarith

/-- For `c ∈ (0, 1)`, `backwardStep c` maps `(0, ∞)` strictly below the identity into `(0, ∞)`. -/
theorem backwardStep_pos_and_lt {c u : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) :
    0 < backwardStep c u ∧ backwardStep c u < u := by
  simp only [backwardStep_apply]
  have hm_pos : 0 < min 1 u := lt_min zero_lt_one hu
  have hm_le : min 1 u ≤ u := min_le_right 1 u
  refine ⟨?_, ?_⟩
  · have : c * min 1 u < u := by
      calc c * min 1 u ≤ c * u := mul_le_mul_of_nonneg_left hm_le hc.1.le
        _ < 1 * u := mul_lt_mul_of_pos_right hc.2 hu
        _ = u := one_mul u
    linarith
  · have : 0 < c * min 1 u := mul_pos hc.1 hm_pos
    linarith

private lemma iterate_backwardStep_pos {c T : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hT : 0 < T) (n : ℕ) :
    0 < (backwardStep c)^[n] T := by
  induction n with
  | zero => simpa using hT
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (backwardStep_pos_and_lt hc ih).1

/-- For every `T, K, j`, `c ↦ scheduleGrid T c K j` is continuous on `ℝ`. -/
theorem continuous_scheduleGrid (T : ℝ) (K j : ℕ) :
    Continuous (fun c ↦ scheduleGrid T c K j) := by
  suffices h : ∀ n : ℕ, Continuous (fun c ↦ (backwardStep c)^[n] T) from h (K + 1 - j)
  intro n
  induction n with
  | zero => exact continuous_const
  | succ m ih =>
    have hstep : Continuous (fun p : ℝ × ℝ ↦ backwardStep p.1 p.2) :=
      continuous_snd.sub (continuous_fst.mul (continuous_const.min continuous_snd))
    have hfun : (fun c ↦ (backwardStep c)^[m + 1] T) =
        fun c ↦ backwardStep c ((backwardStep c)^[m] T) := by
      ext c
      exact Function.iterate_succ_apply' (backwardStep c) m T
    rw [hfun]
    exact hstep.comp (continuous_id.prodMk ih)

@[simp]
theorem scheduleGrid_rate_zero (T : ℝ) (K j : ℕ) : scheduleGrid T 0 K j = T := by
  rw [scheduleGrid_def]
  have hid : backwardStep 0 = id := by ext u; simp [backwardStep]
  simp [hid]

/-- For `T > 0`, `c ↦ scheduleGrid T c K 0` is strictly decreasing on `[0, 1)`. -/
theorem strictAntiOn_scheduleGrid_zero {T : ℝ} (hT : 0 < T) (K : ℕ) :
    StrictAntiOn (fun c ↦ scheduleGrid T c K 0) (Ico (0 : ℝ) 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  simp only [scheduleGrid_zero_index]
  have haux : ∀ n : ℕ, 0 < (backwardStep c₂)^[n] T ∧
      (1 ≤ n → (backwardStep c₂)^[n] T < (backwardStep c₁)^[n] T) := by
    intro n
    induction n with
    | zero => exact ⟨hT, fun h ↦ by omega⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu2_pos : 0 < (backwardStep c₂)^[m] T := ih.1
      have hc2_mem : c₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hc₁.1 hlt, hc₂.2⟩
      have hpos_next : 0 < backwardStep c₂ ((backwardStep c₂)^[m] T) :=
        (backwardStep_pos_and_lt hc2_mem hu2_pos).1
      refine ⟨hpos_next, fun _ ↦ ?_⟩
      have hle_m : (backwardStep c₂)^[m] T ≤ (backwardStep c₁)^[m] T := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · exact (ih.2 hm).le
      have hu1_pos : 0 < (backwardStep c₁)^[m] T := hu2_pos.trans_le hle_m
      have hmono2 := (strictMono_backwardStep hc₂.1 hc₂.2).monotone hle_m
      have hstrict : backwardStep c₂ ((backwardStep c₁)^[m] T) <
          backwardStep c₁ ((backwardStep c₁)^[m] T) := by
        simp only [backwardStep_apply]
        have hm_pos : 0 < min 1 ((backwardStep c₁)^[m] T) := lt_min zero_lt_one hu1_pos
        linarith [mul_lt_mul_of_pos_right hlt hm_pos]
      exact hmono2.trans_lt hstrict
  exact (haux (K + 1)).2 (by omega)

/-- Universal upper bound `c < (log(1 / δ) + T) / K` for any valid discretization grid and step
schedule with `1 ≤ T` and `1 ≤ K`. -/
theorem stepSchedule_upper_bound {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (_hT : 1 ≤ T) (hK : 1 ≤ K) (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) :
    c < (Real.log (1 / δ) + T) / (K : ℝ) := by
  have hc0 : 0 < c := stepSchedule_pos ht hsched
  have hδ : 0 < δ := ht.delta_pos
  have hδT : δ < T := by
    rw [← ht.t_zero, ← ht.t_last]
    exact ht.lt_of_lt (by omega) le_rfl
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hδ_sub_log : 1 ≤ δ - Real.log δ := by linarith [Real.log_le_sub_one_of_pos hδ]
  have hconst_case : (∀ k, 1 ≤ k → k ≤ K + 1 → 1 ≤ t k) →
      c < (Real.log (1 / δ) + T) / (K : ℝ) := by
    intro hall
    have hsum : ((K : ℝ) + 1) * c = T - δ := by
      have hrec : ∀ n ≤ K + 1, t n = δ + (n : ℝ) * c := by
        intro n hn
        induction n with
        | zero => simp [ht.t_zero]
        | succ m ih =>
          have hs := (stepSize_and_pred_of_one_le hsched (k := m + 1) (by omega) hn
            (hall (m + 1) (by omega) hn)).2
          simp only [Nat.add_sub_cancel] at hs
          rw [ih (by omega)] at hs
          push_cast
          linarith
      have hlast := hrec (K + 1) le_rfl
      rw [ht.t_last] at hlast
      push_cast at hlast
      linarith
    have hc_eq : c = (T - δ) / ((K : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [hc_eq, div_lt_div_iff₀ (by positivity) hK_pos, hlog_inv]
    nlinarith
  by_cases hall : ∀ k, 1 ≤ k → k ≤ K + 1 → 1 ≤ t k
  · exact hconst_case hall
  · push Not at hall
    obtain ⟨k₀, hk₀1, hk₀K, hk₀_lt⟩ := hall
    have hc_lt_one : c < 1 := by
      have hp := (stepSize_and_pred_of_le_one hsched hk₀1 hk₀K hk₀_lt.le).2
      have hpos_k0 : 0 < t k₀ := ht.t_pos hk₀K
      have hpos_pred : 0 < t (k₀ - 1) := ht.t_pos (by omega)
      nlinarith
    classical
    let S := (Finset.Icc 1 (K + 1)).filter (fun k ↦ t k ≤ 1)
    have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀1, hk₀K⟩,
      hk₀_lt.le⟩⟩
    let M := S.max' hS_ne
    have hM_mem : M ∈ S := S.max'_mem hS_ne
    have hM_Icc : 1 ≤ M ∧ M ≤ K + 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1
    have htM_le : t M ≤ 1 := (Finset.mem_filter.mp hM_mem).2
    have hprod_le : δ ≤ (1 - c) ^ M * t M := by
      have hrec : ∀ m ≤ M, t (M - m) = (1 - c) ^ m * t M := by
        intro m hm
        induction m with
        | zero => simp
        | succ j ih =>
          rcases eq_or_lt_of_le hm with hEq | hlt
          · have hsub1 : M - (j + 1) = 0 := by omega
            have hsub2 : M - j = 1 := by omega
            have hp := (stepSize_and_pred_of_le_one hsched (k := 1) le_rfl (by omega)
              ((ht.le_of_le hM_Icc.1 hM_Icc.2).trans htM_le)).2
            simp only [Nat.sub_self] at hp
            have h1 : t 1 = (1 - c) ^ j * t M := by
              have h_ih := ih (by omega)
              rwa [hsub2] at h_ih
            rw [hsub1, hp, h1]
            ring
          · have hsub1 : M - (j + 1) = (M - j) - 1 := by omega
            have hMj_le : t (M - j) ≤ 1 :=
              (ht.le_of_le (by omega) hM_Icc.2).trans htM_le
            have hp := (stepSize_and_pred_of_le_one hsched (k := M - j) (by omega) (by omega)
              hMj_le).2
            rw [hsub1, hp, ih (by omega)]
            ring
      have h0 := hrec M le_rfl
      rw [Nat.sub_self, ht.t_zero] at h0
      exact h0.le
    have hδ_pow : δ ≤ (1 - c) ^ M := by
      have hpos : 0 ≤ (1 - c) ^ M := pow_nonneg (by linarith) M
      nlinarith [ht.t_pos hM_Icc.2]
    have hMc_le : (M : ℝ) * c ≤ Real.log (1 / δ) := by
      have h1c_pos : 0 < 1 - c := by linarith
      have hlog1 : Real.log δ ≤ Real.log ((1 - c) ^ M) :=
        Real.log_le_log hδ hδ_pow
      rw [Real.log_pow] at hlog1
      have hlog_1c : Real.log (1 - c) ≤ -c := by linarith [Real.log_le_sub_one_of_pos h1c_pos]
      have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rw [hlog_inv]
      nlinarith
    rcases eq_or_lt_of_le hM_Icc.2 with hM_top | hM_lt
    · rw [hM_top] at hMc_le
      rw [lt_div_iff₀ hK_pos]
      push_cast at hMc_le
      linarith
    · have hgt_above : ∀ k, M + 1 ≤ k → k ≤ K + 1 → 1 < t k := by
        intro k hkM hkK
        by_contra! hle1
        have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkK⟩, hle1⟩
        have := S.le_max' k hk_mem
        omega
      have htail : ∀ j ≤ K + 1 - M, t (M + j) = t M + (j : ℝ) * c := by
        intro j hj
        induction j with
        | zero => simp
        | succ m ih =>
          have hp := (stepSize_and_pred_of_one_le hsched (k := M + m + 1) (by omega) (by omega)
            (hgt_above (M + m + 1) (by omega) (by omega)).le).2
          simp only [Nat.add_sub_cancel] at hp
          have hidx : M + (m + 1) = M + m + 1 := by omega
          rw [hidx]
          have hm1 := ih (by omega)
          push_cast
          linarith
      have hlast := htail (K + 1 - M) le_rfl
      have hidx : M + (K + 1 - M) = K + 1 := by omega
      rw [hidx, ht.t_last, Nat.cast_sub hM_Icc.2, Nat.cast_add, Nat.cast_one] at hlast
      have htM_gt : 1 - c < t M := by
        have hp := (stepSize_and_pred_of_one_le hsched (k := M + 1) (by omega) (by omega)
          (hgt_above (M + 1) le_rfl (by omega)).le).2
        simp only [Nat.add_sub_cancel] at hp
        have := hgt_above (M + 1) le_rfl (by omega)
        linarith
      rw [lt_div_iff₀ hK_pos]
      linarith

/-- Whenever `log(1 / δ) + T ≤ K` and `1 ≤ T`, any valid step schedule satisfies `c < 1`. -/
theorem stepSchedule_lt_one {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (hT : 1 ≤ T) (hK : Real.log (1 / δ) + T ≤ (K : ℝ))
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) :
    c < 1 := by
  have hδ : 0 < δ := ht.delta_pos
  have hδT : δ < T := by
    rw [← ht.t_zero, ← ht.t_last]
    exact ht.lt_of_lt (by omega) le_rfl
  have hpos_rhs : 1 ≤ Real.log (1 / δ) + T := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hδ]
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := hpos_rhs.trans hK
    exact_mod_cast this
  have hub := stepSchedule_upper_bound hT hK1 ht hsched
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  exact hub.trans_le ((div_le_one hK_pos).mpr hK)

/-- Sharp universal lower bound `(log(1 / δ) + T - 1) / (K + 2) ≤ c / (1 - c)` for any valid step
schedule when `1 ≤ T`, `δ ≤ 1`, and `c < 1`. -/
theorem stepSchedule_lower_bound_div_one_sub {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (hT : 1 ≤ T) (hδ1 : δ ≤ 1) (hc1 : c < 1) (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) :
    (Real.log (1 / δ) + T - 1) / ((K : ℝ) + 2) ≤ c / (1 - c) := by
  have hc0 : 0 < c := stepSchedule_pos ht hsched
  have h1c_pos : 0 < 1 - c := by linarith
  have hδ : 0 < δ := ht.delta_pos
  have hlog_1c : -Real.log (1 - c) ≤ c / (1 - c) := by
    have h1 : 1 / (1 - c) ≤ Real.exp (c / (1 - c)) := by
      have := Real.add_one_le_exp (c / (1 - c))
      have hid : c / (1 - c) + 1 = 1 / (1 - c) := by field_simp [h1c_pos.ne']; ring
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_exp] at h2
    exact h2
  classical
  let S := (Finset.Icc 0 (K + 1)).filter (fun k ↦ t k ≤ 1)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    ht.t_zero.trans_le hδ1⟩
  let M := S.max' ⟨0, h0_mem⟩
  have hM_mem : M ∈ S := S.max'_mem ⟨0, h0_mem⟩
  have hM_le_K1 : M ≤ K + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
  have htM_le : t M ≤ 1 := (Finset.mem_filter.mp hM_mem).2
  have hrec : δ = (1 - c) ^ M * t M := by
    have haux : ∀ m ≤ M, t (M - m) = (1 - c) ^ m * t M := by
      intro m hm
      induction m with
      | zero => simp
      | succ j ih =>
        have hMj_le : t (M - j) ≤ 1 := (ht.le_of_le (by omega) hM_le_K1).trans htM_le
        have hp := (stepSize_and_pred_of_le_one hsched (k := M - j) (by omega) (by omega)
          hMj_le).2
        have hsub : M - (j + 1) = M - j - 1 := by omega
        rw [hsub, hp, ih (by omega)]
        ring
    have h0 := haux M le_rfl
    rw [Nat.sub_self, ht.t_zero] at h0
    exact h0
  rw [div_le_iff₀ (by positivity)]
  rcases eq_or_lt_of_le hM_le_K1 with hM_top | hM_lt
  · rw [hM_top] at hrec htM_le
    have hT_eq1 : T = 1 := le_antisymm (ht.t_last ▸ htM_le) hT
    rw [ht.t_last, hT_eq1, mul_one] at hrec
    have hlog_eq : Real.log (1 / δ) = ((K : ℝ) + 1) * (-Real.log (1 - c)) := by
      rw [hrec, one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [hlog_eq, hT_eq1]
    have hmul : ((K : ℝ) + 1) * (-Real.log (1 - c)) ≤ ((K : ℝ) + 1) * (c / (1 - c)) :=
      mul_le_mul_of_nonneg_left hlog_1c (by positivity)
    have hpos_div : 0 ≤ c / (1 - c) := div_nonneg hc0.le h1c_pos.le
    linarith
  · have hgt_above : ∀ k, M + 1 ≤ k → k ≤ K + 1 → 1 < t k := by
      intro k hkM hkK
      by_contra! hle1
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkK⟩, hle1⟩
      have := S.le_max' k hk_mem
      omega
    have htM_gt : 1 - c < t M := by
      have hp := (stepSize_and_pred_of_one_le hsched (k := M + 1) (by omega) (by omega)
        (hgt_above (M + 1) le_rfl (by omega)).le).2
      simp only [Nat.add_sub_cancel] at hp
      have := hgt_above (M + 1) le_rfl (by omega)
      linarith
    have hδ_gt : (1 - c) ^ (M + 1) < δ := by
      rw [hrec, pow_succ]
      exact mul_lt_mul_of_pos_left htM_gt (pow_pos h1c_pos M)
    have hlog_le : Real.log (1 / δ) ≤ ((M : ℝ) + 1) * (c / (1 - c)) := by
      have h1 : Real.log ((1 - c) ^ (M + 1)) ≤ Real.log δ :=
        Real.log_le_log (pow_pos h1c_pos _) hδ_gt.le
      rw [Real.log_pow] at h1
      have h2 : Real.log (1 / δ) ≤ ((M : ℝ) + 1) * (-Real.log (1 - c)) := by
        rw [one_div, Real.log_inv]
        push_cast at h1 ⊢
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_1c (by positivity))
    have htail : ∀ j ≤ K + 1 - M, t (M + j) = t M + (j : ℝ) * c := by
      intro j hj
      induction j with
      | zero => simp
      | succ m ih =>
        have hp := (stepSize_and_pred_of_one_le hsched (k := M + m + 1) (by omega) (by omega)
          (hgt_above (M + m + 1) (by omega) (by omega)).le).2
        simp only [Nat.add_sub_cancel] at hp
        have hidx : M + (m + 1) = M + m + 1 := by omega
        rw [hidx]
        have hm1 := ih (by omega)
        push_cast
        linarith
    have hlast := htail (K + 1 - M) le_rfl
    have hidx : M + (K + 1 - M) = K + 1 := by omega
    rw [hidx, ht.t_last, Nat.cast_sub hM_le_K1, Nat.cast_add, Nat.cast_one] at hlast
    have hT_sub : T - 1 ≤ ((K : ℝ) + 1 - M) * c := by linarith
    have hc_le_div : c ≤ c / (1 - c) :=
      le_div_self hc0.le h1c_pos (by linarith)
    have htail_div : ((K : ℝ) + 1 - M) * c ≤ ((K : ℝ) + 1 - M) * (c / (1 - c)) := by
      have hsub_nn : (0 : ℝ) ≤ (K : ℝ) + 1 - M := by
        have : (M : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hM_le_K1
        linarith
      exact mul_le_mul_of_nonneg_left hc_le_div hsub_nn
    calc Real.log (1 / δ) + T - 1
        ≤ ((M : ℝ) + 1) * (c / (1 - c)) + ((K : ℝ) + 1 - M) * (c / (1 - c)) := by linarith
      _ = (c / (1 - c)) * ((K : ℝ) + 2) := by ring

/-- When `1 ≤ T`, `δ ≤ 1`, and `c ≤ 1 / 2`, any valid step schedule satisfies
`(log(1 / δ) + T - 1) / (2 * (K + 2)) ≤ c`, matching `c = Θ((log(1 / δ) + T) / K)`. -/
theorem stepSchedule_lower_bound {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (hT : 1 ≤ T) (hδ1 : δ ≤ 1) (hc_half : c ≤ 1 / 2) (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) :
    (Real.log (1 / δ) + T - 1) / (2 * ((K : ℝ) + 2)) ≤ c := by
  have hc0 : 0 < c := stepSchedule_pos ht hsched
  have h1 := stepSchedule_lower_bound_div_one_sub hT hδ1 (by linarith) ht hsched
  have hdiv : c / (1 - c) ≤ 2 * c := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 := h1.trans hdiv
  rw [div_le_iff₀ (by positivity)] at h1 ⊢
  nlinarith

/-- Existence of a valid discretization grid `0 < δ = t_0 < ... < t_{K+1} = T` and rate `c > 0`
satisfying `h_k = c min(1, t_k)` and `c < (log(1 / δ) + T) / K` whenever `1 ≤ d`, `1 ≤ T`,
`0 < δ < T`, and `d * (log(1 / δ) + T) < K`. -/
theorem exists_validGrid_stepSchedule {d K : ℕ} (hd : 1 ≤ d) {T δ : ℝ}
    (hT : 1 ≤ T) (hδ : 0 < δ) (hδT : δ < T)
    (hK : (d : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ)) :
    ∃ c : ℝ, ∃ t : ℕ → ℝ,
      0 < c ∧
      c < (Real.log (1 / δ) + T) / (K : ℝ) ∧
      IsValidGrid t K δ T ∧
      IsStepSchedule t K c := by
  have hpos_sum : 1 < Real.log (1 / δ) + T := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hδ]
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hK_gt_sum : Real.log (1 / δ) + T < (K : ℝ) := by
    calc Real.log (1 / δ) + T = 1 * (Real.log (1 / δ) + T) := (one_mul _).symm
      _ ≤ (d : ℝ) * (Real.log (1 / δ) + T) :=
          mul_le_mul_of_nonneg_right hd_ge1 (by linarith)
      _ < (K : ℝ) := hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := hpos_sum.trans hK_gt_sum
    exact_mod_cast this.le
  have hex_c1 : ∃ c₁ ∈ Ioo (0 : ℝ) 1, scheduleGrid T c₁ K 0 ≤ δ := by
    rcases le_or_gt 1 δ with h1δ | hδ1
    · let c₁ := (T - δ) / ((K : ℝ) + 1)
      have hc1_pos : 0 < c₁ := div_pos (sub_pos.mpr hδT) (by positivity)
      have hc1_lt1 : c₁ < 1 := by
        rw [div_lt_one (by positivity)]
        have hlog : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos hδ
        have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
        linarith
      refine ⟨c₁, ⟨hc1_pos, hc1_lt1⟩, ?_⟩
      rw [scheduleGrid_zero_index]
      have hrec : ∀ n ≤ K + 1, (backwardStep c₁)^[n] T = T - (n : ℝ) * c₁ := by
        intro n hn
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          have hge1 : 1 ≤ T - (m : ℝ) * c₁ := by
            have hm_le : (m : ℝ) * c₁ ≤ ((K : ℝ) + 1) * c₁ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ K + 1)) hc1_pos.le
            have hK1_mul : ((K : ℝ) + 1) * c₁ = T - δ := mul_div_cancel₀ _ (by positivity)
            linarith
          simp only [backwardStep_apply, min_eq_left hge1]
          push_cast
          ring
      rw [hrec (K + 1) le_rfl]
      push_cast
      have hK1_mul : ((K : ℝ) + 1) * c₁ = T - δ := mul_div_cancel₀ _ (by positivity)
      linarith
    · have hlog_pos : 0 < Real.log (1 / δ) :=
        Real.log_pos ((one_lt_div hδ).mpr hδ1)
      have hTK : T < (K : ℝ) := by linarith
      have hK_pos : (0 : ℝ) < K := by linarith
      let c₁ := max (T / (K : ℝ)) (1 - δ)
      have hc1_pos : 0 < c₁ := lt_max_of_lt_left (div_pos (by linarith) hK_pos)
      have hc1_lt1 : c₁ < 1 :=
        max_lt ((div_lt_one hK_pos).mpr hTK) (by linarith)
      refine ⟨c₁, ⟨hc1_pos, hc1_lt1⟩, ?_⟩
      rw [scheduleGrid_zero_index]
      let u : ℕ → ℝ := fun n ↦ (backwardStep c₁)^[n] T
      have hu_pos : ∀ n, 0 < u n := iterate_backwardStep_pos ⟨hc1_pos, hc1_lt1⟩ (by linarith)
      have hu_anti : Antitone u := by
        refine antitone_nat_of_succ_le fun n ↦ ?_
        simp only [u, Function.iterate_succ_apply']
        exact (backwardStep_pos_and_lt ⟨hc1_pos, hc1_lt1⟩ (hu_pos n)).2.le
      have huK_le1 : u K ≤ 1 := by
        by_contra! hgt1
        have hlin : ∀ n ≤ K, u n ≤ T - (n : ℝ) * c₁ := by
          intro n hn
          induction n with
          | zero => simp [u]
          | succ m ih =>
            have hum_ge1 : 1 ≤ u m := hgt1.le.trans (hu_anti (by omega))
            have hstep : u (m + 1) = u m - c₁ := by
              simp only [u, Function.iterate_succ_apply', backwardStep_apply,
                min_eq_left hum_ge1, mul_one]
            have hm := ih (by omega)
            push_cast
            linarith
        have hK_step := hlin K le_rfl
        have hc1_ge : T / (K : ℝ) ≤ c₁ := le_max_left _ _
        have hmul : T ≤ (K : ℝ) * c₁ := by
          calc T = (K : ℝ) * (T / (K : ℝ)) := (mul_div_cancel₀ T hK_pos.ne').symm
            _ ≤ (K : ℝ) * c₁ := mul_le_mul_of_nonneg_left hc1_ge hK_pos.le
        linarith
      change u (K + 1) ≤ δ
      have hstep : u (K + 1) = (1 - c₁) * u K := by
        simp only [u, Function.iterate_succ_apply', backwardStep_apply, min_eq_right huK_le1]
        ring
      have h1c_le : 1 - c₁ ≤ δ := by
        have : 1 - δ ≤ c₁ := le_max_right _ _
        linarith
      rw [hstep]
      calc (1 - c₁) * u K ≤ (1 - c₁) * 1 :=
            mul_le_mul_of_nonneg_left huK_le1 (by linarith)
        _ ≤ δ := by linarith
  obtain ⟨c₁, hc₁, hf_le⟩ := hex_c1
  have hcont : ContinuousOn (fun c ↦ scheduleGrid T c K 0) (Icc 0 c₁) :=
    (continuous_scheduleGrid T K 0).continuousOn
  have hmem : δ ∈ Icc (scheduleGrid T c₁ K 0) (scheduleGrid T 0 K 0) := by
    rw [scheduleGrid_rate_zero]
    exact ⟨hf_le, hδT.le⟩
  obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc' hc₁.1.le hcont hmem
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_Icc.1 with h0 | hpos
    · dsimp only at hc_eq
      rw [← h0, scheduleGrid_rate_zero] at hc_eq
      linarith
    · exact hpos
  have hc_lt1 : c < 1 := hc_Icc.2.trans_lt hc₁.2
  let t := scheduleGrid T c K
  have ht_pos : ∀ j ≤ K + 1, 0 < t j := fun j _ ↦
    iterate_backwardStep_pos ⟨hc_pos, hc_lt1⟩ (by linarith) (K + 1 - j)
  have hgrid : IsValidGrid t K δ T :=
    { delta_pos := hδ
      t_zero := hc_eq
      t_last := scheduleGrid_last T c K
      strict_mono := fun k hk ↦ by
        have hpred := scheduleGrid_pred T c K (k := k + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hpred
        change t k < t (k + 1)
        dsimp only [t]
        rw [hpred]
        exact (backwardStep_pos_and_lt ⟨hc_pos, hc_lt1⟩ (ht_pos (k + 1) (by omega))).2 }
  have hsched : IsStepSchedule t K c := by
    rw [isStepSchedule_iff]
    intro k hk1 hkK
    rw [stepSize_apply]
    have hpred := scheduleGrid_pred T c K hk1 hkK
    change t k - scheduleGrid T c K (k - 1) = c * min 1 (t k)
    dsimp only [t]
    rw [hpred]
    change t k - (t k - c * min 1 (t k)) = c * min 1 (t k)
    ring
  exact ⟨c, t, hc_pos, stepSchedule_upper_bound hT hK1 hgrid hsched, hgrid, hsched⟩

/-! ### Uniform Upper Bound on the Laplacian Constant -/

/-- Explicit dimension-independent upper bound `laplacianConstant d ≤ e^{18}` for all `1 ≤ d`. -/
theorem laplacianConstant_le_exp_eighteen {d : ℕ} (hd : 1 ≤ d) :
    laplacianConstant d ≤ Real.exp 18 := by
  rw [laplacianConstant_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set L := Real.log d
  have hL : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr hd)
  have hbase_pos : 0 ≤ 1 + 2 * L / d + 6 / (d : ℝ) := by positivity
  have hbase_le : 1 + 2 * L / d + 6 / (d : ℝ) ≤ Real.exp ((2 * L + 6) / d) := by
    have heq : 1 + 2 * L / d + 6 / (d : ℝ) = (2 * L + 6) / d + 1 := by ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hrpow : (1 + 2 * L / d + 6 / (d : ℝ)) ^ (L + 3) ≤
      Real.exp (((2 * L + 6) / d) * (L + 3)) := by
    calc (1 + 2 * L / d + 6 / (d : ℝ)) ^ (L + 3)
        ≤ (Real.exp ((2 * L + 6) / d)) ^ (L + 3) :=
          Real.rpow_le_rpow hbase_pos hbase_le (by linarith)
      _ = Real.exp (((2 * L + 6) / d) * (L + 3)) := (Real.exp_mul _ _).symm
  have hd_ge_quad : (1 + L / 2) ^ 2 ≤ (d : ℝ) := by
    have h1 := Real.add_one_le_exp (L / 2)
    have hsq : (1 + L / 2) ^ 2 ≤ Real.exp (L / 2) ^ 2 := by
      have : L / 2 + 1 = 1 + L / 2 := by ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hexp2 : Real.exp (L / 2) ^ 2 = (d : ℝ) := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hd_pos]
    linarith
  have hexp_arg : ((2 * L + 6) / d) * (L + 3) ≤ 18 := by
    have heq : ((2 * L + 6) / d) * (L + 3) = 2 * (L + 3) ^ 2 / d := by ring
    rw [heq, div_le_iff₀ hd_pos]
    have h9 : (L + 3) ^ 2 ≤ 9 * (1 + L / 2) ^ 2 := by nlinarith
    linarith
  have hnum_le : (1 + 2 * L / d + 6 / (d : ℝ)) ^ (L + 3) ≤ Real.exp 18 :=
    hrpow.trans (Real.exp_le_exp.mpr hexp_arg)
  calc (1 + 2 * L / d + 6 / (d : ℝ)) ^ (L + 3) / (1 + L)
      ≤ Real.exp 18 / 1 := by
        exact div_le_div₀ (Real.exp_pos 18).le hnum_le zero_lt_one (by linarith)
    _ = Real.exp 18 := div_one _

/-- There exists an absolute constant `C_lap > 0` bounding `laplacianConstant d` uniformly for all
`d ≥ 2`. -/
theorem laplacianConstant_bdd :
    ∃ C_lap > 0, ∀ d : ℕ, 2 ≤ d → laplacianConstant d ≤ C_lap :=
  ⟨Real.exp 18, Real.exp_pos 18, fun _ hd ↦ laplacianConstant_le_exp_eighteen (by omega)⟩

end Papers.arxiv_2508_16306
