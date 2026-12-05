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

public import Papers.arxiv_2508_16306.Defs
public import Papers.arxiv_2508_16306.ScheduleCalculus

import Papers.arxiv_2508_16306.DiscretizationTelescoping
import Papers.arxiv_2508_16306.GaussianSmoothing
import Papers.arxiv_2508_16306.KLDecomposition
import Papers.arxiv_2508_16306.ProbabilityFlow
import Papers.arxiv_2508_16306.ProbabilityFlowGrowth
import Papers.arxiv_2508_16306.ScoreMoments
import Papers.arxiv_2508_16306.ScoreRegularity
import Papers.arxiv_2508_16306.SpatialBounds

/-!
# Aggregated Discretization Error Bound Across the Grid (`arXiv:2508.16306v1`)

This module translates the per-step original-coordinate discretization squared error to rescaled
coordinates via Lemma A.3, combines Lemma A.18 with the telescoping coefficients
`telescopingCoeffR2` and `telescopingCoeffR1_2`, and sums over `k ∈ Finset.Icc 2 (K + 1)` to
establish the total discretization error bound `O(d^2 c^2 + d^2 c^3 K)` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_16306.sum_step_discretization_le`: aggregated discretization error sum
  `∑ k ∈ Icc 2 (K + 1), w_k E_{p_{t_k}}[‖y_{t_k → t_{k-2}} - z_{t_{k-2}}‖^2] ≤ C_1 d^2 c^2 +
  C_2 d^2 c^3 K`.

## Source correspondence

* `main.tex`, Section A.4 (,
  lines 1096–1128).

## Formalization Notes

None (uses the companion `e^{2 h'_k}` bound
`SpatialBounds.rescaled_discretization_error_bound_exp_two` derived alongside literal Lemma A.18
`SpatialBounds.rescaled_discretization_error_bound`, aggregated via `telescopingCoeffR2` and
`telescopingCoeffR1_2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Per-Step Original-to-Rescaled Discretization Aggregation -/

private lemma step_discretization_orig_le_rescaled {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
        ∂ouMarginal pData (t k) ≤
      2 * Real.exp (-2 * t (k - 2)) *
        (∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
          ∂rescaledMarginal pData (t k)) +
        2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k) := by
  have ht_a : 0 < t (k - 2) := hg.t_pos (by omega)
  have ht_b : 0 < t k := hg.t_pos hkK
  have hm_scale : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t k) • z) :=
    ((continuous_const (y := Real.exp (-t k))).smul continuous_id).measurable
  have hc1 : Continuous (trueMidpoint pData t k) := by
    rw [show trueMidpoint pData t k = pfFlow pData (t k) (t (k - 2)) from
      funext (trueMidpoint_def pData t k)]
    exact (contDiff_pfFlow pData ht_b ht_a).continuous
  have hc2 : Continuous (discretizedTrueMidpoint pData t k) := by
    rw [show discretizedTrueMidpoint pData t k = fun x ↦
        Real.exp (stepSize t k + stepSize t (k - 1)) • x +
          (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) • score pData (t k) x from
      funext (discretizedTrueMidpoint_def pData t k)]
    exact ((continuous_const (y := Real.exp (stepSize t k + stepSize t (k - 1)))).smul
      continuous_id).add
      ((continuous_const (y := Real.exp (stepSize t k + stepSize t (k - 1)) - 1)).smul
        (contDiff_score pData ht_b).continuous)
  have hcont : Continuous (fun x ↦
      ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2) :=
    (hc1.sub hc2).norm.pow 2
  have hint_lhs : Integrable (fun z ↦
      ‖trueMidpoint pData t k (Real.exp (-t k) • z) -
        discretizedTrueMidpoint pData t k (Real.exp (-t k) • z)‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
    have h := integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData hg hk2 hkK
    rwa [ouMarginal_eq_map_rescaledMarginal pData ht_b.le,
      integrable_map_measure hcont.aestronglyMeasurable hm_scale.aemeasurable] at h
  have hint_res :=
    integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq pData hg hk2 hkK
  have hint_sc : Integrable (fun z ↦ ‖rescaledScore pData (t k) z‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
    simpa only [Real.rpow_two] using
      integrable_norm_rescaledScore_rpow pData ht_b (p := 2) (by norm_num)
  rw [ouMarginal_eq_map_rescaledMarginal pData ht_b.le,
    integral_map hm_scale.aemeasurable hcont.aestronglyMeasurable]
  have hmono : ∫ z, ‖trueMidpoint pData t k (Real.exp (-t k) • z) -
        discretizedTrueMidpoint pData t k (Real.exp (-t k) • z)‖ ^ 2
        ∂rescaledMarginal pData (t k) ≤
      ∫ z, (2 * Real.exp (-2 * t (k - 2)) *
          ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2 +
        2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ‖rescaledScore pData (t k) z‖ ^ 2) ∂rescaledMarginal pData (t k) := by
    refine integral_mono hint_lhs ((hint_res.const_mul _).add (hint_sc.const_mul _)) fun z ↦ ?_
    have hz_eq : z = Real.exp (t k) • (Real.exp (-t k) • z) := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hsc : score pData (t k) (Real.exp (-t k) • z) =
        Real.exp (t k) • rescaledScore pData (t k) z := by
      rw [score_eq_exp_smul_rescaledScore pData ht_b, ← hz_eq]
    have htrue_eq : Real.exp (t (k - 2)) • trueMidpoint pData t k (Real.exp (-t k) • z) =
        rescaledTrueMidpoint pData t k z := by
      rw [trueMidpoint_def, rescaledTrueMidpoint_def,
        pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht_b ht_a, ← hz_eq, smul_smul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_smul]
    simpa only [htrue_eq, twoStepSize_apply] using
      norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le pData t k hz_eq hsc
  refine hmono.trans_eq ?_
  rw [integral_add (hint_res.const_mul _) (hint_sc.const_mul _),
    integral_const_mul, integral_const_mul, mul_assoc]

private lemma step_shift_score_term_le {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c)
    (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
        (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)) ≤
      8192 * (d : ℝ) ^ 2 * c ^ 3 := by
  have hs0 : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
  have hsk : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have htk : 0 < t k := ht.t_pos hkK
  have htkm2 : 0 < t (k - 2) := ht.t_pos (by omega)
  have h2s_pos : 0 < twoStepSize t k := by rw [twoStepSize_apply]; linarith
  have h2s_le : twoStepSize t k ≤ 2 * stepSize t k := by
    rw [twoStepSize_apply]
    linarith [stepSize_mono ht hsched (i := k - 1) (j := k) (by omega) (by omega) hkK]
  have h2s_le1 : twoStepSize t k ≤ 1 := by
    have := stepSize_le_rate ht hsched (by omega) hkK
    linarith [hc.2]
  have hexp_m1 : Real.exp (twoStepSize t k) - 1 ≤ 4 * stepSize t k := by
    linarith [exp_sub_one_le_two_mul h2s_pos.le h2s_le1]
  have hpow4 : (Real.exp (twoStepSize t k) - 1) ^ 4 ≤ 256 * stepSize t k ^ 4 := by
    have hm1_nn : 0 ≤ Real.exp (twoStepSize t k) - 1 := by
      linarith [Real.add_one_le_exp (twoStepSize t k)]
    exact (pow_le_pow_left₀ hm1_nn hexp_m1 4).trans_eq (by ring)
  have hden_ge : stepSize t k ≤ Real.exp (2 * stepSize t (k - 1)) - 1 := by
    have h1 := Real.add_one_le_exp (2 * stepSize t (k - 1))
    have h2 := stepSize_le_two_mul_pred ht hsched hc hk2 hkK
    linarith
  have hsc := integral_norm_rescaledScore_sq_le pData htk
  have hou_km2_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos htkm2
  have hou_k_pos : 0 < ouVariance (t k) := ouVariance_pos htk
  have hou_mono : ouVariance (t (k - 2)) ≤ ouVariance (t k) :=
    ouVariance_mono (ht.le_of_le (by omega) hkK)
  have hexp_ratio : Real.exp (2 * t (k - 2)) / rescaledVariance (t k) ≤
      1 / ouVariance (t (k - 2)) := by
    rw [rescaledVariance_eq_exp_mul_ouVariance (t k)]
    have hexp_le : Real.exp (2 * t (k - 2)) ≤ Real.exp (2 * t k) :=
      Real.exp_le_exp.mpr (by linarith [ht.le_of_le (i := k - 2) (j := k) (by omega) hkK])
    calc Real.exp (2 * t (k - 2)) / (Real.exp (2 * t k) * ouVariance (t k))
        ≤ Real.exp (2 * t k) / (Real.exp (2 * t k) * ouVariance (t k)) :=
          div_le_div_of_nonneg_right hexp_le (by positivity)
      _ = 1 / ouVariance (t k) := by
          field_simp [(Real.exp_pos (2 * t k)).ne', hou_k_pos.ne']
      _ ≤ 1 / ouVariance (t (k - 2)) :=
          div_le_div_of_nonneg_left zero_le_one hou_km2_pos hou_mono
  have hint_nn : 0 ≤ ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsc_le : Real.exp (2 * t (k - 2)) *
      ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k) ≤
      (d : ℝ) / ouVariance (t (k - 2)) := by
    calc Real.exp (2 * t (k - 2)) *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)
        ≤ Real.exp (2 * t (k - 2)) * ((d : ℝ) / rescaledVariance (t k)) :=
          mul_le_mul_of_nonneg_left hsc (Real.exp_pos _).le
      _ = (d : ℝ) * (Real.exp (2 * t (k - 2)) / rescaledVariance (t k)) := by ring
      _ ≤ (d : ℝ) * (1 / ouVariance (t (k - 2))) :=
          mul_le_mul_of_nonneg_left hexp_ratio (Nat.cast_nonneg d)
      _ = (d : ℝ) / ouVariance (t (k - 2)) := by ring
  rw [exp_neg_div_ouVariance_eq hs0]
  have hstep1 : 1 / (Real.exp (2 * stepSize t (k - 1)) - 1) *
      (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
        ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)) ≤
      (2⁻¹ * (256 * stepSize t k ^ 4) * ((d : ℝ) / ouVariance (t (k - 2)))) /
        stepSize t k := by
    have hprod_le : 2⁻¹ * (Real.exp (twoStepSize t k) - 1) ^ 4 *
        (Real.exp (2 * t (k - 2)) *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)) ≤
        2⁻¹ * (256 * stepSize t k ^ 4) * ((d : ℝ) / ouVariance (t (k - 2))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hpow4 (by positivity)) hsc_le
        (mul_nonneg (Real.exp_pos _).le hint_nn) (by positivity)
    have hrew : 1 / (Real.exp (2 * stepSize t (k - 1)) - 1) *
        (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)) =
        (2⁻¹ * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          (Real.exp (2 * t (k - 2)) *
            ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k))) /
          (Real.exp (2 * stepSize t (k - 1)) - 1) := by
      ring
    rw [hrew]
    exact div_le_div₀ (by positivity) hprod_le hsk hden_ge
  have hvar := stepSize_le_four_mul_ouVariance_sub_two ht hsched hc hk2 hkK
  have hcube : stepSize t k ^ 3 ≤ (4 * c * ouVariance (t (k - 2))) ^ 3 :=
    pow_le_pow_left₀ hsk.le hvar 3
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    nlinarith
  have hou_lt1 : ouVariance (t (k - 2)) ≤ 1 := (ouVariance_lt_one _).le
  have hou_sq_le1 : ouVariance (t (k - 2)) ^ 2 ≤ 1 := by nlinarith [hou_km2_pos]
  have hc0 : 0 ≤ c := hc.1.le
  refine hstep1.trans ?_
  calc (2⁻¹ * (256 * stepSize t k ^ 4) * ((d : ℝ) / ouVariance (t (k - 2)))) / stepSize t k
      = 128 * (d : ℝ) * (stepSize t k ^ 3 / ouVariance (t (k - 2))) := by
        field_simp [hsk.ne', hou_km2_pos.ne']
        ring
    _ ≤ 128 * (d : ℝ) * ((4 * c * ouVariance (t (k - 2))) ^ 3 / ouVariance (t (k - 2))) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcube hou_km2_pos.le)
          (by positivity)
    _ = 8192 * (d : ℝ) * c ^ 3 * ouVariance (t (k - 2)) ^ 2 := by
        field_simp [hou_km2_pos.ne']
        ring
    _ ≤ 8192 * (d : ℝ) ^ 2 * c ^ 3 * 1 := by
        have h1 : 8192 * (d : ℝ) * c ^ 3 ≤ 8192 * (d : ℝ) ^ 2 * c ^ 3 := by
          have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc0 3
          nlinarith
        exact mul_le_mul h1 hou_sq_le1 (sq_nonneg _) (by positivity)
    _ = 8192 * (d : ℝ) ^ 2 * c ^ 3 := mul_one _

private lemma step_cubic_rescaled_weight_le {d : ℕ} (hd : 1 ≤ d)
    {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c)
    (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
        (Real.exp (2 * twoStepSize t k) - 1) /
        ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) ≤
      8192 * (2 * Real.exp 21 + 22 * Real.exp 3) * (d : ℝ) ^ 2 * c ^ 3 := by
  have h2s_pos : 0 < twoStepSize t k := by
    rw [twoStepSize_apply]
    linarith [ht.stepSize_pos (k := k) (by omega) hkK,
      ht.stepSize_pos (k := k - 1) (by omega) (by omega)]
  have h2s_le1 : twoStepSize t k ≤ 1 := by
    rw [twoStepSize_apply]
    linarith [stepSize_le_rate ht hsched (k := k) (by omega) hkK,
      stepSize_le_rate ht hsched (k := k - 1) (by omega) (by omega), hc.2]
  have hexp_h' : Real.exp (twoStepSize t k) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_le1
  have hexp_double : Real.exp (2 * twoStepSize t k) * (Real.exp (2 * twoStepSize t k) - 1) ≤
      2 * Real.exp 2 * (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1)) := by
    have hsq : Real.exp (2 * twoStepSize t k) =
        Real.exp (twoStepSize t k) * Real.exp (twoStepSize t k) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm1_nn : 0 ≤ Real.exp (twoStepSize t k) - 1 := by
      linarith [Real.add_one_le_exp (twoStepSize t k)]
    have hfac : Real.exp (twoStepSize t k) + 1 ≤ 2 * Real.exp 1 := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith
    have hdiff : Real.exp (2 * twoStepSize t k) - 1 =
        (Real.exp (twoStepSize t k) + 1) * (Real.exp (twoStepSize t k) - 1) := by
      rw [hsq]; ring
    rw [hdiff, hsq]
    calc (Real.exp (twoStepSize t k) * Real.exp (twoStepSize t k)) *
          ((Real.exp (twoStepSize t k) + 1) * (Real.exp (twoStepSize t k) - 1))
        = (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) + 1)) *
            (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1)) := by ring
      _ ≤ (Real.exp 1 * (2 * Real.exp 1)) *
            (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le hm1_nn)
          exact mul_le_mul hexp_h' hfac (by positivity) (Real.exp_pos 1).le
      _ = 2 * Real.exp 2 * (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1)) := by
          have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
          linear_combination 2 * Real.exp (twoStepSize t k) *
            (Real.exp (twoStepSize t k) - 1) * h2
  have hw_le := discretizationCubicWeight_le ht hsched hc hk2 hkK
  have hs0 : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
  have hden_pos : 0 < (Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3 :=
    mul_pos (by linarith [Real.add_one_le_exp (2 * stepSize t (k - 1))])
      (pow_pos (ouVariance_pos (ht.t_pos (by omega))) 3)
  have hc0 : 0 ≤ c := hc.1.le
  have hw2_le : twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
      (Real.exp (2 * twoStepSize t k) - 1) /
      ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) ≤
      4096 * Real.exp 3 * c ^ 3 := by
    calc twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (Real.exp (2 * twoStepSize t k) - 1) /
          ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3)
        ≤ (2 * Real.exp 2) * (twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
            (Real.exp (twoStepSize t k) - 1) /
            ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3)) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (by linear_combination twoStepSize t k ^ 3 * hexp_double) hden_pos.le
      _ ≤ (2 * Real.exp 2) * (2048 * Real.exp 1 * c ^ 3) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = 4096 * Real.exp 3 * c ^ 3 := by
          have hexp3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
          linear_combination 4096 * c ^ 3 * hexp3
  have hCd : laplacianConstant d ≤ Real.exp 18 := laplacianConstant_le_exp_eighteen hd
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    nlinarith
  have hpref_le : 2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) ≤
      2 * (2 * Real.exp 18 + 22) * (d : ℝ) ^ 2 := by
    have hd2_nn : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hpref_nn : 0 ≤ 2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) := by
    have := (laplacianConstant_pos hd).le
    positivity
  have hlhs_eq : 2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
      twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
      (Real.exp (2 * twoStepSize t k) - 1) /
      ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) =
      (2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ))) *
        (twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (Real.exp (2 * twoStepSize t k) - 1) /
          ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3)) := by
    ring
  rw [hlhs_eq]
  have h1 := mul_le_mul hpref_le hw2_le
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (by linarith [Real.add_one_le_exp (2 * twoStepSize t k)])) hden_pos.le)
    (by positivity)
  refine h1.trans_eq ?_
  have hexp21 : Real.exp 18 * Real.exp 3 = Real.exp 21 := by rw [← Real.exp_add]; norm_num
  linear_combination 16384 * (d : ℝ) ^ 2 * c ^ 3 * hexp21

/-- Aggregated discretization error bound across the reverse discretization grid `Icc 2 (K + 1)`.
-/
theorem sum_step_discretization_le {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c)
    (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∑ k ∈ Finset.Icc 2 (K + 1),
        Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
          ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
            ∂ouMarginal pData (t k)) ≤
      3904 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 +
        (16384 * Real.exp 21 + 180224 * Real.exp 3 + 27328 * Real.exp 3 + 8192) *
          (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by
  have hc0 : 0 ≤ c := hc.1.le
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · have hIcc : Finset.Icc 2 (0 + 1) = ∅ := by decide
    rw [hIcc, Finset.sum_empty]
    positivity
  have hstep_pt : ∀ k ∈ Finset.Icc 2 (K + 1),
      Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
          ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
            ∂ouMarginal pData (t k) ≤
        (8192 * (2 * Real.exp 21 + 22 * Real.exp 3) * (d : ℝ) ^ 2 * c ^ 3 +
          8192 * (d : ℝ) ^ 2 * c ^ 3) +
        -(2 * telescopingCoeffR2 t k *
            (discretizationPotentialR pData (t k) -
              discretizationPotentialR pData (t (k - 2)))) +
        -(2 * telescopingCoeffR1_2 t k *
            (discretizationPotentialR1 pData (t k) -
              discretizationPotentialR1 pData (t (k - 2)))) := by
    intro k hk
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
    have hs0 : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
    have hou0 : 0 < ouVariance (stepSize t (k - 1)) := ouVariance_pos hs0
    have hw_nn : 0 ≤ Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) :=
      div_nonneg (Real.exp_pos _).le hou0.le
    have horig := step_discretization_orig_le_rescaled pData ht hk2 hkK
    have hm1 := mul_le_mul_of_nonneg_left horig hw_nn
    have hres := rescaled_discretization_error_bound_exp_two hd pData ht hk2 hkK
    have hw2_nn :
        0 ≤ 2 * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) := by
      positivity
    have hres_mul := mul_le_mul_of_nonneg_left hres hw2_nn
    have hshift_bd := step_shift_score_term_le hd pData ht hsched hc hk2 hkK
    have hcub_bd := step_cubic_rescaled_weight_le hd ht hsched hc hk2 hkK
    have hexp_eq := exp_neg_div_ouVariance_eq hs0
    have hden_exp_ne : Real.exp (2 * stepSize t (k - 1)) - 1 ≠ 0 :=
      (by linarith [Real.add_one_le_exp (2 * stepSize t (k - 1))] :
        0 < Real.exp (2 * stepSize t (k - 1)) - 1).ne'
    have hou_km2_ne : ouVariance (t (k - 2)) ≠ 0 :=
      (ouVariance_pos (ht.t_pos (by omega))).ne'
    have hcub_eq : 2 * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) *
        (((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (Real.exp (2 * twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3) =
        2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (Real.exp (2 * twoStepSize t k) - 1) /
          ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2)) ^ 3) := by
      rw [hexp_eq]
      field_simp [hden_exp_ne, hou_km2_ne]
    have hR2_eq : 2 * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) *
        (twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2)))) =
        2 * telescopingCoeffR2 t k *
          (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))) := by
      rw [hexp_eq, telescopingCoeffR2_eq]
      ring
    have hR1_eq : 2 * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) *
        (twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) / ouVariance (t (k - 2)) *
          (discretizationPotentialR1 pData (t k) -
            discretizationPotentialR1 pData (t (k - 2)))) =
        2 * telescopingCoeffR1_2 t k *
          (discretizationPotentialR1 pData (t k) -
            discretizationPotentialR1 pData (t (k - 2))) := by
      rw [hexp_eq, telescopingCoeffR1_2_eq]
      field_simp [hden_exp_ne, hou_km2_ne]
    have hm1' : Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
        ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
          ∂ouMarginal pData (t k) ≤
        2 * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) *
          (Real.exp (-2 * t (k - 2)) *
            ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
              ∂rescaledMarginal pData (t k)) +
        Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
          (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
            ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k)) := by
      linarith
    rw [mul_sub, mul_sub, hcub_eq, hR2_eq, hR1_eq] at hres_mul
    linarith
  have hsum_step : (∑ k ∈ Finset.Icc 2 (K + 1),
      Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
        ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
          ∂ouMarginal pData (t k)) ≤
      ((8192 * (2 * Real.exp 21 + 22 * Real.exp 3) * (d : ℝ) ^ 2 * c ^ 3 +
          8192 * (d : ℝ) ^ 2 * c ^ 3) * (K : ℝ)) +
        (∑ k ∈ Finset.Icc 2 (K + 1),
          -((2 * telescopingCoeffR2 t k) *
            (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))))) +
        (∑ k ∈ Finset.Icc 2 (K + 1),
          -((2 * telescopingCoeffR1_2 t k) *
            (discretizationPotentialR1 pData (t k) -
              discretizationPotentialR1 pData (t (k - 2))))) := by
    refine (Finset.sum_le_sum hstep_pt).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show K + 1 + 1 - 2 = K by omega, nsmul_eq_mul]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring))
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  have htelR := sum_neg_mul_sub_two_le hK1
    (a := fun k ↦ 2 * telescopingCoeffR2 t k) (F := discretizationPotentialR pData)
    (fun k hk2 hkK ↦ mul_nonneg zero_le_two (telescopingCoeffR2_pos ht hk2 hkK).1.le)
    (fun _ ↦ discretizationPotentialR_nonneg pData _) t
  have htelR1 := sum_neg_mul_sub_two_le hK1
    (a := fun k ↦ 2 * telescopingCoeffR1_2 t k) (F := discretizationPotentialR1 pData)
    (fun k hk2 hkK ↦ mul_nonneg zero_le_two (telescopingCoeffR2_pos ht hk2 hkK).2.le)
    (fun _ ↦ discretizationPotentialR1_nonneg pData _) t
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    nlinarith
  have hbd_R : ∀ k, 2 ≤ k → k ≤ K + 1 →
      2 * telescopingCoeffR2 t k * discretizationPotentialR pData (t (k - 2)) ≤
        1792 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
    intro k hk2 hkK
    have ht_km2 : 0 < t (k - 2) := ht.t_pos (by omega)
    have hou_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos ht_km2
    have h2s_le1 : twoStepSize t k ≤ 1 := by
      rw [twoStepSize_apply]
      linarith [stepSize_le_rate ht hsched (k := k) (by omega) hkK,
        stepSize_le_rate ht hsched (k := k - 1) (by omega) (by omega), hc.2]
    have hR2_le :
        telescopingCoeffR2 t k ≤ 128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2)) ^ 2 := by
      rw [telescopingCoeffR2_def]
      have h1 := (telescopingCoeffR_le ht hsched hc hk2 hkK).2
      have h2 : Real.exp (twoStepSize t k) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_le1
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc telescopingCoeffR t k * Real.exp (twoStepSize t k)
          ≤ (128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2)) ^ 2) * Real.exp 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = 128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2)) ^ 2 := by
            linear_combination 128 * c ^ 2 * ouVariance (t (k - 2)) ^ 2 * hexp2
    have hpot_le : discretizationPotentialR pData (t (k - 2)) ≤
        7 * (d : ℝ) ^ 2 / ouVariance (t (k - 2)) ^ 2 := by
      refine (discretizationPotentialR_le pData ht_km2).trans ?_
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have hcoeff_nn : 0 ≤ 2 * telescopingCoeffR2 t k :=
      mul_nonneg zero_le_two (telescopingCoeffR2_pos ht hk2 hkK).1.le
    calc 2 * telescopingCoeffR2 t k * discretizationPotentialR pData (t (k - 2))
        ≤ 2 * (128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2)) ^ 2) *
            (7 * (d : ℝ) ^ 2 / ouVariance (t (k - 2)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR2_le zero_le_two) hpot_le
            (discretizationPotentialR_nonneg pData _) (by positivity)
      _ = 1792 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
          field_simp [hou_pos.ne']; ring
  have hbd_R1 : ∀ k, 2 ≤ k → k ≤ K + 1 →
      2 * telescopingCoeffR1_2 t k * discretizationPotentialR1 pData (t (k - 2)) ≤
        160 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
    intro k hk2 hkK
    have ht_km2 : 0 < t (k - 2) := ht.t_pos (by omega)
    have hou_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos ht_km2
    have h2s_le1 : twoStepSize t k ≤ 1 := by
      rw [twoStepSize_apply]
      linarith [stepSize_le_rate ht hsched (k := k) (by omega) hkK,
        stepSize_le_rate ht hsched (k := k - 1) (by omega) (by omega), hc.2]
    have hR1_2_le :
        telescopingCoeffR1_2 t k ≤ 128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2)) := by
      rw [telescopingCoeffR1_2_def, telescopingCoeffR1_def]
      have hR := (telescopingCoeffR_le ht hsched hc hk2 hkK).2
      have hdiv : telescopingCoeffR t k / ouVariance (t (k - 2)) ≤
          128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2)) := by
        rw [div_le_iff₀ hou_pos]
        exact hR.trans_eq (by ring)
      have h2 : Real.exp (twoStepSize t k) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_le1
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc telescopingCoeffR t k / ouVariance (t (k - 2)) * Real.exp (twoStepSize t k)
          ≤ (128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2))) * Real.exp 1 :=
            mul_le_mul hdiv h2 (Real.exp_pos _).le (by positivity)
        _ = 128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2)) := by
            linear_combination 128 * c ^ 2 * ouVariance (t (k - 2)) * hexp2
    have hpot_le := discretizationPotentialR1_le pData ht_km2
    calc 2 * telescopingCoeffR1_2 t k * discretizationPotentialR1 pData (t (k - 2))
        ≤ 2 * (128 * Real.exp 2 * c ^ 2 * ouVariance (t (k - 2))) *
            ((5 * (d : ℝ) ^ 2) / (8 * ouVariance (t (k - 2)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR1_2_le zero_le_two) hpot_le
            (discretizationPotentialR1_nonneg pData _) (by positivity)
      _ = 160 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
          field_simp [hou_pos.ne']; ring
  have htel_R_sum : (∑ k ∈ Finset.Icc 2 (K - 1),
      (2 * telescopingCoeffR2 t (k + 2) - 2 * telescopingCoeffR2 t k) *
        discretizationPotentialR pData (t k)) ≤
      25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (K - 1),
        (2 * telescopingCoeffR2 t (k + 2) - 2 * telescopingCoeffR2 t k) *
          discretizationPotentialR pData (t k) ≤
          25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 := by
      intro k hk
      obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
      have hk_pos : 0 < t k := ht.t_pos (by omega)
      have hou_pos : 0 < ouVariance (t k) := ouVariance_pos hk_pos
      have hdiff := telescopingCoeffR2_sub_le ht hsched hc hk2 (by omega)
      have hpot := (discretizationPotentialR_le pData hk_pos).trans
        (div_le_div_of_nonneg_right (by nlinarith : 2 * (d : ℝ) ^ 2 + 5 * d ≤ 7 * (d : ℝ) ^ 2)
          (sq_nonneg _))
      have hpot_nn : 0 ≤ discretizationPotentialR pData (t k) :=
        discretizationPotentialR_nonneg pData _
      calc (2 * telescopingCoeffR2 t (k + 2) - 2 * telescopingCoeffR2 t k) *
            discretizationPotentialR pData (t k)
          = 2 * (telescopingCoeffR2 t (k + 2) - telescopingCoeffR2 t k) *
              discretizationPotentialR pData (t k) := by ring
        _ ≤ (2 * (1792 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2)) *
              (7 * (d : ℝ) ^ 2 / ouVariance (t k) ^ 2) := by
            rcases le_total (telescopingCoeffR2 t (k + 2) - telescopingCoeffR2 t k) 0 with hle | hge
            · refine (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpot_nn).trans ?_
              exact mul_nonneg (by positivity) (div_nonneg (by positivity) (sq_nonneg _))
            · exact mul_le_mul (by linarith) hpot hpot_nn (by positivity)
        _ = 25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 := by
            field_simp [hou_pos.ne']; ring
    have hcard : ((Finset.Icc 2 (K - 1)).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : K - 1 + 1 - 2 ≤ K)
    calc (∑ k ∈ Finset.Icc 2 (K - 1),
          (2 * telescopingCoeffR2 t (k + 2) - 2 * telescopingCoeffR2 t k) *
            discretizationPotentialR pData (t k))
        ≤ ∑ _ ∈ Finset.Icc 2 (K - 1), (25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 (K - 1)).card : ℝ) * (25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 25088 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by ring
  have htel_R1_sum : (∑ k ∈ Finset.Icc 2 (K - 1),
      (2 * telescopingCoeffR1_2 t (k + 2) - 2 * telescopingCoeffR1_2 t k) *
        discretizationPotentialR1 pData (t k)) ≤
      2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (K - 1),
        (2 * telescopingCoeffR1_2 t (k + 2) - 2 * telescopingCoeffR1_2 t k) *
          discretizationPotentialR1 pData (t k) ≤
          2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 := by
      intro k hk
      obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
      have hk_pos : 0 < t k := ht.t_pos (by omega)
      have hou_pos : 0 < ouVariance (t k) := ouVariance_pos hk_pos
      have hdiff := telescopingCoeffR1_2_sub_le ht hsched hc hk2 (by omega)
      have hpot := discretizationPotentialR1_le pData hk_pos
      have hpot_nn : 0 ≤ discretizationPotentialR1 pData (t k) :=
        discretizationPotentialR1_nonneg pData _
      calc (2 * telescopingCoeffR1_2 t (k + 2) - 2 * telescopingCoeffR1_2 t k) *
            discretizationPotentialR1 pData (t k)
          = 2 * (telescopingCoeffR1_2 t (k + 2) - telescopingCoeffR1_2 t k) *
              discretizationPotentialR1 pData (t k) := by ring
        _ ≤ (2 * (1792 * Real.exp 3 * c ^ 3 * ouVariance (t k))) *
              ((5 * (d : ℝ) ^ 2) / (8 * ouVariance (t k))) := by
            rcases le_total (telescopingCoeffR1_2 t (k + 2) - telescopingCoeffR1_2 t k) 0 with
              hle | hge
            · refine (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpot_nn).trans ?_
              exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
            · exact mul_le_mul (by linarith) hpot hpot_nn (by positivity)
        _ = 2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 := by
            field_simp [hou_pos.ne']; ring
    have hcard : ((Finset.Icc 2 (K - 1)).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : K - 1 + 1 - 2 ≤ K)
    calc (∑ k ∈ Finset.Icc 2 (K - 1),
          (2 * telescopingCoeffR1_2 t (k + 2) - 2 * telescopingCoeffR1_2 t k) *
            discretizationPotentialR1 pData (t k))
        ≤ ∑ _ ∈ Finset.Icc 2 (K - 1), (2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 (K - 1)).card : ℝ) * (2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2240 * Real.exp 3 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by ring
  have hbd2_R := hbd_R 2 le_rfl (by omega)
  have hbd2_R1 := hbd_R1 2 le_rfl (by omega)
  have hbd3_R : (if 2 ≤ K then 2 * telescopingCoeffR2 t 3 * discretizationPotentialR pData (t 1)
      else 0) ≤ 1792 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
    by_cases h2 : 2 ≤ K
    · simp only [h2, ↓reduceIte]; exact hbd_R 3 (by omega) (by omega)
    · simp only [h2, ↓reduceIte]; positivity
  have hbd3_R1 : (if 2 ≤ K then 2 * telescopingCoeffR1_2 t 3 * discretizationPotentialR1 pData (t 1)
      else 0) ≤ 160 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 := by
    by_cases h2 : 2 ≤ K
    · simp only [h2, ↓reduceIte]; exact hbd_R1 3 (by omega) (by omega)
    · simp only [h2, ↓reduceIte]; positivity
  linarith

end Papers.arxiv_2508_16306

end
