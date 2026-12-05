module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.SingleBandwidthBias
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Single-Bandwidth Bias Expansion and Second-Order Conditional Density Taylor Expansion

This module proves the single-bandwidth functional kernel bias expansion (Theorem 3.1) and the
second-order Parzen--Rosenblatt conditional density Taylor expansion with uniform and local
remainder bounds of Birke and Greger (`arXiv:2511.16389v1`) in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».bias_functionalKernelEst`: single-bandwidth bias expansion for
  general functional Nadaraya--Watson estimators (Theorem 3.1).
- `Papers.«arxiv-2511.16389».condDensityRemainder_secondOrder`: second-order Parzen--Rosenblatt
  conditional density Taylor expansion with uniform and local remainder bounds.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Theorem 3.1 (`\label{Ferraty07T1}`, lines 339--344): `bias_functionalKernelEst`.
- Parzen--Rosenblatt second-order Taylor expansion (lines 345, 759--766):
  `condDensityRemainder_secondOrder`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Single-Bandwidth Functional Kernel Bias (Theorem 3.1) -/

section SingleBandwidthBiasExpansion

private lemma oracle_radial_bias_isLittleO {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {mΦ : E → ℝ} {χ : E} {h : ℕ → ℝ}
    (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0) :
    (fun n ↦
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
      φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n) =o[atTop] h := by
  have hτ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s := fun s hs ↦
    ge_of_tendsto' (hτ s hs) fun n ↦ smallBallRatio_nonneg P X₀ χ (h n) s
  have hM1_pos : 0 < kernelMomentOne K τ₀ := kernelMomentOne_pos hK hτ_nn
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let num : ℕ → ℝ := fun n ↦
    (∫ ω, (‖X₀ ω - χ‖ / h n) * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  let den : ℕ → ℝ := fun n ↦
    (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  have hnum_lim : Tendsto num atTop (𝓝 (kernelMomentZero K τ₀)) :=
    tendsto_integral_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ
  have hden_lim : Tendsto den atTop (𝓝 (kernelMomentOne K τ₀)) :=
    tendsto_integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ
  have hquot_lim : Tendsto (fun n ↦ num n / den n) atTop
      (𝓝 (kernelMomentZero K τ₀ / kernelMomentOne K τ₀)) :=
    hnum_lim.div hden_lim hM1_pos.ne'
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hderiv_lim : Tendsto (fun s ↦ φ s / s) (𝓝[Set.Ioi 0] 0) (𝓝 φ'₀) := by
    have h1 : Tendsto (slope φ 0) (𝓝[Set.Ici (0 : ℝ) \ {0}] 0) (𝓝 φ'₀) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv
    have h_eq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := Set.ext fun x ↦
      ⟨fun hx ↦ lt_of_le_of_ne hx.1 (Ne.symm hx.2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rw [h_eq] at h1
    refine h1.congr fun s ↦ ?_
    rw [slope_def_field, hrad.1, sub_zero, sub_zero]
  have hε_pos : 0 < c * K 1 / (2 * K 0) := by positivity
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv_lim
    (c * K 1 / (2 * K 0)) hε_pos
  have hquot_ev : ∀ᶠ n in atTop,
      |φ'₀| * |num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀| ≤ c / 2 := by
    by_cases hφ0 : φ'₀ = 0
    · exact .of_forall fun n ↦ by simp [hφ0]; linarith
    · have hφ_abs : 0 < |φ'₀| := abs_pos.mpr hφ0
      filter_upwards [eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hquot_lim (c / (2 * |φ'₀|)) (by positivity))] with n hn
      rw [Real.dist_eq] at hn
      calc |φ'₀| * |num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀|
          ≤ |φ'₀| * (c / (2 * |φ'₀|)) := mul_le_mul_of_nonneg_left hn.le hφ_abs.le
        _ = c / 2 := by field_simp
  filter_upwards [hb.eventually_smallBallProb_pos,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 δ hδ_pos), hquot_ev]
    with n ⟨_, hL⟩ hh_lt hq_ev
  have hh : 0 < h n := hb.1 n
  have hh_lt_δ : h n < δ := by
    have hdist : dist (h n) 0 < δ := hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_pos hh] at hdist
  have hh_le_δ : h n ≤ δ := hh_lt_δ.le
  have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P :=
    (mul_pos hK1_pos hL).trans_le hK_bds.1
  have hrad_eq : ∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P =
      ∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P :=
    (hrad.2.2 K hK.measurable ⟨K 0, fun t ↦ by
      rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h n) hh).2
  have hN_meas : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
    (continuous_sub_right χ).norm.measurable.comp hX₀
  have hK_meas_ω : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) :=
    hK.measurable.comp (hN_meas.div_const (h n))
  have hφK_int : Integrable (fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)) P := by
    refine Integrable.of_bound ((hrad.2.1.comp hN_meas).mul hK_meas_ω).aestronglyMeasurable
      ((|φ'₀| + c * K 1 / (2 * K 0)) * h n * K 0) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
    by_cases hω : ‖X₀ ω - χ‖ ≤ h n
    · have hφ_le : |φ (‖X₀ ω - χ‖)| ≤ (|φ'₀| + c * K 1 / (2 * K 0)) * h n := by
        rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
        · rw [← hs0, hrad.1, abs_zero]; positivity
        · have hd : dist (‖X₀ ω - χ‖) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
            exact hω.trans_lt hh_lt_δ
          have hsub := hδ_bound hs_pos hd
          rw [Real.dist_eq] at hsub
          have h1 : |φ (‖X₀ ω - χ‖) / ‖X₀ ω - χ‖| ≤ |φ'₀| + c * K 1 / (2 * K 0) := by
            linarith [abs_sub_abs_le_abs_sub (φ (‖X₀ ω - χ‖) / ‖X₀ ω - χ‖) φ'₀]
          rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hω (by positivity))
      exact mul_le_mul hφ_le (hK.le_zero _) (hK.nonneg _) (by positivity)
    · have hgt : ‖X₀ ω - χ‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
        hω ((div_le_one hh).mp hm.2)
      rw [hK.1 _ hgt, mul_zero]; positivity
  have hNK_int : Integrable (fun ω ↦ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) P := by
    refine Integrable.of_bound (hN_meas.mul hK_meas_ω).aestronglyMeasurable (h n * K 0)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hK.nonneg _)]
    by_cases hω : ‖X₀ ω - χ‖ ≤ h n
    · exact mul_le_mul hω (hK.le_zero _) (hK.nonneg _) hh.le
    · have hgt : ‖X₀ ω - χ‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
        hω ((div_le_one hh).mp hm.2)
      rw [hK.1 _ hgt, mul_zero]; positivity
  have hrem_int : |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P| ≤
      (c * K 1 / (2 * K 0)) * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P := by
    calc |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P|
        ≤ ∫ ω, |(φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω ↦ (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n))
      _ ≤ ∫ ω, (c * K 1 / (2 * K 0)) * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) ∂P := by
          refine integral_mono ((hφK_int.sub (hNK_int.const_mul φ'₀)).congr
            (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).norm (hNK_int.const_mul _)
            fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
            · rw [← hs0, hrad.1]; simp
            · have hd : dist (‖X₀ ω - χ‖) 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
                exact hω.trans_lt hh_lt_δ
              have hsub := hδ_bound hs_pos hd
              rw [Real.dist_eq, div_sub' hs_pos.ne', abs_div, abs_of_pos hs_pos,
                div_lt_iff₀ hs_pos, mul_comm ‖X₀ ω - χ‖ φ'₀] at hsub
              calc |φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖| * K (‖X₀ ω - χ‖ / h n)
                  ≤ ((c * K 1 / (2 * K 0)) * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) :=
                    mul_le_mul_of_nonneg_right hsub.le (hK.nonneg _)
                _ = (c * K 1 / (2 * K 0)) * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) := by ring
          · have hgt : ‖X₀ ω - χ‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
              hω ((div_le_one hh).mp hm.2)
            rw [hK.1 _ hgt, mul_zero, mul_zero]; positivity
      _ = (c * K 1 / (2 * K 0)) * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P :=
          integral_const_mul _ _
  have hNK_le : ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P ≤
      h n * (K 0 * smallBallProb P X₀ χ (h n)) := by
    calc ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P
        ≤ ∫ ω, h n * K (‖X₀ ω - χ‖ / h n) ∂P := by
          refine integral_mono hNK_int ((Integrable.of_bound hK_meas_ω.aestronglyMeasurable (K 0)
            (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _))
            |>.const_mul (h n)) fun ω ↦ ?_
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · exact mul_le_mul_of_nonneg_right hω (hK.nonneg _)
          · have hgt : ‖X₀ ω - χ‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
              hω ((div_le_one hh).mp hm.2)
            rw [hK.1 _ hgt, mul_zero, mul_zero]
      _ = h n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := integral_const_mul _ _
      _ ≤ h n * (K 0 * smallBallProb P X₀ χ (h n)) :=
          mul_le_mul_of_nonneg_left hK_bds.2.1 hh.le
  have hterm1 :
      |(∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)| ≤ (c / 2) * h n := by
    rw [abs_div, abs_of_pos hμK_pos]
    calc |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P| /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
        ≤ ((c * K 1 / (2 * K 0)) * (h n * (K 0 * smallBallProb P X₀ χ (h n)))) /
            (K 1 * smallBallProb P X₀ χ (h n)) := by
          refine div_le_div₀ (by positivity)
            (hrem_int.trans (mul_le_mul_of_nonneg_left hNK_le hε_pos.le))
            (mul_pos hK1_pos hL) hK_bds.1
      _ = (c / 2) * h n := by
          have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
          have hK0_ne : K 0 ≠ 0 := hK0_pos.ne'
          have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
          field_simp
  have hsplit :
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n =
      (∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) +
        φ'₀ * (num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n := by
    rw [hrad_eq]
    have hsub_int :
        ∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P =
          (∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) -
            φ'₀ * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P := by
      have hcongr : (fun ω ↦ (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)) =
          fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) -
            φ'₀ * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) := by ext ω; ring
      rw [hcongr, integral_sub hφK_int (hNK_int.const_mul φ'₀), integral_const_mul]
    have hnum_eq :
        ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P =
          h n * (num n * smallBallProb P X₀ χ (h n)) := by
      have h1 : num n * smallBallProb P X₀ χ (h n) =
          ∫ ω, (‖X₀ ω - χ‖ / h n) * K (‖X₀ ω - χ‖ / h n) ∂P :=
        div_mul_cancel₀ _ hL.ne'
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hh_ne : h n ≠ 0 := hh.ne'
      field_simp
    have hden_eq : ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P = den n * smallBallProb P X₀ χ (h n) :=
      (div_mul_cancel₀ _ hL.ne').symm
    rw [hsub_int, hnum_eq, hden_eq]
    have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
    field_simp
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, hsplit]
  calc |(∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) +
        φ'₀ * (num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n|
      ≤ |(∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)| +
        |φ'₀ * (num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n| :=
        abs_add_le _ _
    _ ≤ (c / 2) * h n +
          (|φ'₀| * |num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀|) * h n := by
        refine add_le_add hterm1 ?_
        rw [abs_mul, abs_mul, abs_of_pos hh]
    _ ≤ (c / 2) * h n + (c / 2) * h n :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hq_ev hh.le)
    _ = c * h n := by ring

private lemma oracle_rem_div_isLittleO {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E}
    {h ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) (hρ : ∀ n, 0 ≤ ρ n)
    {R : ℕ → E → ℝ}
    (hR_int : ∀ n, Integrable (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P)
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * ρ n) :
    (fun n ↦
      (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ)
      =o[atTop] ρ := by
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hR_ev⟩ := hR_local (c * K 1 / K 0) (by positivity)
  filter_upwards [hb.eventually_smallBallProb_pos,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 δ hδ_pos), hR_ev]
    with n ⟨_, hL⟩ hh_lt hR_n
  have hh : 0 < h n := hb.1 n
  have hh_le_δ : h n ≤ δ := by
    have hdist : dist (h n) 0 < δ := hh_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos hh] at hdist
    exact hdist.le
  have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P :=
    (mul_pos hK1_pos hL).trans_le hK_bds.1
  have hK_meas_ω : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable.comp hX₀).div_const (h n))
  have hK_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) P :=
    Integrable.of_bound hK_meas_ω.aestronglyMeasurable (K 0)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have hsub_int : Integrable (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)) P := by
    have hcongr : (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) - R n χ * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; ring
    rw [hcongr]; exact (hR_int n).sub (hK_int.const_mul (R n χ))
  have heq :
      (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ =
        (∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) := by
    have hcongr : (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) - R n χ * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; ring
    rw [hcongr, integral_sub (hR_int n) (hK_int.const_mul (R n χ)), integral_const_mul, sub_div,
      mul_div_cancel_right₀ _ hμK_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ n), heq, abs_div, abs_of_pos hμK_pos]
  have hnum_le : |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P| ≤
      (c * K 1 / K 0) * ρ n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := by
    calc |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P|
        ≤ ∫ ω, |(R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)| ∂P :=
          norm_integral_le_integral_norm
            (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n))
      _ ≤ ∫ ω, ((c * K 1 / K 0) * ρ n) * K (‖X₀ ω - χ‖ / h n) ∂P := by
          refine integral_mono hsub_int.norm (hK_int.const_mul _) fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · exact mul_le_mul_of_nonneg_right (hR_n (X₀ ω) (hω.trans hh_le_δ)) (hK.nonneg _)
          · have hgt : ‖X₀ ω - χ‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
              hω ((div_le_one hh).mp hm.2)
            rw [hK.1 _ hgt, mul_zero, mul_zero]
      _ = (c * K 1 / K 0) * ρ n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := integral_const_mul _ _
  have hρn : 0 ≤ ρ n := hρ n
  calc |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P| / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
      ≤ ((c * K 1 / K 0) * ρ n * (K 0 * smallBallProb P X₀ χ (h n))) /
          (K 1 * smallBallProb P X₀ χ (h n)) := by
        refine div_le_div₀ (by positivity)
          (hnum_le.trans (mul_le_mul_of_nonneg_left hK_bds.2.1 (by positivity)))
          (mul_pos hK1_pos hL) hK_bds.1
    _ = c * ρ n := by
        have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
        have hK0_ne : K 0 ≠ 0 := hK0_pos.ne'
        have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
        field_simp

private lemma bias_functionalKernelEst_aux {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ} {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {χ : E} {h ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) (hρ : ∀ n, 0 ≤ ρ n)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * ρ n) :
    ∃ r_rad r_rem : ℕ → ℝ,
      (∀ n,
        (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n + R n χ +
          r_rad n + r_rem n) ∧
      r_rad =o[atTop] h ∧
      r_rem =o[atTop] ρ := by
  let gX : ℕ → E → ℝ := fun n x ↦ K (‖x - χ‖ / h n)
  have hgX_meas : ∀ n, Measurable (gX n) := fun n ↦
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const (h n))
  have hgX_bdd : ∀ n, ∃ M, ∀ x, |gX n x| ≤ M := fun n ↦
    ⟨K 0, fun x ↦ by rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
  have hK_ω_int : ∀ n, Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) P := fun n ↦
    Integrable.of_bound ((hgX_meas n).comp hX₀).aestronglyMeasurable (K 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have hmΦ_int : ∀ n, Integrable (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P := by
    intro n
    have h1 := (hrad.2.2 K hK.measurable ⟨K 0, fun t ↦ by
      rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h n) (hb.1 n)).1
    have hcongr : (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) + mΦ χ * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; ring
    rw [hcongr]; exact h1.add ((hK_ω_int n).const_mul (mΦ χ))
  have hR_int : ∀ n, Integrable (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P := by
    intro n
    have htot := ((hcm n).integrable_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)).2
    have hcongr : (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ (mΦ (X₀ ω) + R n (X₀ ω)) * gX n (X₀ ω) - mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; dsimp [gX]; ring
    rw [hcongr]; exact htot.sub (hmΦ_int n)
  let r_rad : ℕ → ℝ := fun n ↦
    (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
    φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n
  let r_rem : ℕ → ℝ := fun n ↦
    (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ
  refine ⟨r_rad, r_rem, fun n ↦ ?_,
    oracle_radial_bias_isLittleO (P := P) (χ := χ) hX₀ hK hb hτ hrad hφ_deriv,
    oracle_rem_div_isLittleO (P := P) (χ := χ) hX₀ hK hb hρ hR_int hR_local⟩
  have hpull := (hcm n).integral_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)
  have hΦ_int : Integrable (fun ω ↦ Φ n (Y₀ ω) * gX n (X₀ ω)) P :=
    ((hcm n).integrable_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)).1
  have hnum_eq :
      ∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P =
        (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) +
          ∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P := by
    have h1 : (fun ω ↦ (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ Φ n (Y₀ ω) * gX n (X₀ ω) - mΦ χ * K (‖X₀ ω - χ‖ / h n) := by ext ω; dsimp [gX]; ring
    have h2 : (fun ω ↦ (mΦ (X₀ ω) + R n (X₀ ω)) * gX n (X₀ ω)) =
        fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n) + R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; dsimp [gX]; ring
    have h3 : (fun ω ↦ (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n)) =
        fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n) - mΦ χ * K (‖X₀ ω - χ‖ / h n) := by
      ext ω; ring
    rw [h1, integral_sub hΦ_int ((hK_ω_int n).const_mul (mΦ χ)), hpull, h2,
      integral_add (hmΦ_int n) (hR_int n), h3,
      integral_sub (hmΦ_int n) ((hK_ω_int n).const_mul (mΦ χ))]
    ring
  dsimp [r_rad, r_rem]
  rw [hnum_eq, add_div]
  ring

/-- Single-bandwidth bias expansion for the general functional kernel estimator (Theorem 3.1,
`\label{Ferraty07T1}`): under Assumptions $A_0$, $A_1'$, $A_2$--$A_4$, local conditional second
moment boundedness of $\Phi_n(Y_0) - m_\Phi(\chi)$ on small balls around $\chi$, and local $o(h_n)$
variation of the conditional bias remainder $R_n(\cdot)$,
$$\mathbb{E}[\widehat{m}_{\Phi_n}(\chi) - m_\Phi(\chi)] =
\varphi'_{\Phi,\chi}(0) \frac{M_{0,\chi}}{M_{1,\chi}} h_n + R_n(\chi) +
O((n L_\chi(h_n))^{-1}) + o(h_n).$$ -/
theorem bias_functionalKernelEst {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n}, (Φ n (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (h n))
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * h n) :
    ∃ r_ratio r_bias : ℕ → ℝ,
      (∀ n, ∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n + R n χ +
          r_ratio n + r_bias n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_bias =o[atTop] h := by
  obtain ⟨r_rad, r_rem, horacle, hr_rad, hr_rem⟩ :=
    bias_functionalKernelEst_aux (P := P) (χ := χ) hX₀ hK hcm hb (fun n ↦ (hb.1 n).le) hτ
      hrad hφ_deriv hR_local
  obtain ⟨M₂, hM₂_nn, hloc_ev⟩ := hloc_L2
  let r_ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P) -
      (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
  let C : ℝ := |mΦ χ| * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
    ((2 * K 0 ^ 2 / K 1 ^ 2 + 2 * K 0 ^ 3 / K 1 ^ 3 +
        3 * (K 0 / K 1) * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
        6 * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) ^ (3 : ℕ)) *
      Real.sqrt M₂)
  refine ⟨r_ratio, fun n ↦ r_rad n + r_rem n, fun n ↦ ?_, ?_, hr_rad.add hr_rem⟩
  · have hr :
        r_ratio n + (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) =
        ∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P := sub_add_cancel _ _
    rw [← hr, horacle n]; ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hb.eventually_smallBallProb_pos, hloc_ev] with n ⟨hn1, hL⟩ hloc_n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hL), ← div_eq_mul_inv]
    exact abs_bias_sub_oracle_le hn1 hX_meas hY_meas hindep hX₀ hY₀ hid hK
      (hΦ_meas n) (hΦ_L2 n) (hb.1 n) hL hM₂_nn hloc_n

end SingleBandwidthBiasExpansion

/-! ### 2. Parzen--Rosenblatt Conditional Density Taylor Expansions -/

section CondDensityTaylor

/-- Shifting `y` by `-v * b` for `v ∈ [-1, 1]` and `0 < b ≤ δ` stays inside
`Metric.closedBall y δ`. -/
lemma mem_closedBall_sub_mul_of_mem_Icc {y δ b v : ℝ} (hb : 0 < b) (hbδ : b ≤ δ)
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    y - v * b ∈ Metric.closedBall y δ := by
  rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_pos hb]
  exact mul_le_of_le_one_left hb.le (abs_le.mpr hv) |>.trans hbδ

/-- Integrability of `v ↦ g v * f (y - v * b)` for a bounded measurable kernel `g` supported on
`[-1, 1]` and a function `f` continuous on `Metric.closedBall y δ`. -/
lemma integrable_kernel_mul_density_shift {g f : ℝ → ℝ}
    (hg_supp : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → g t = 0) (hg_meas : Measurable g)
    (hg_bdd : ∃ M, ∀ t, |g t| ≤ M) {y δ b : ℝ} (hb : 0 < b) (hbδ : b ≤ δ)
    (hf_cont : ContinuousOn f (Metric.closedBall y δ)) :
    Integrable (fun v ↦ g v * f (y - v * b)) volume := by
  obtain ⟨M_g, hMg⟩ := hg_bdd
  obtain ⟨M_f, hMf⟩ := (isCompact_closedBall y δ).exists_bound_of_continuousOn hf_cont
  have hcont_sub : Continuous (fun v : ℝ ↦ y - v * b) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have hf_cont_on : ContinuousOn (fun v ↦ f (y - v * b)) (Set.Icc (-1 : ℝ) 1) :=
    hf_cont.comp hcont_sub.continuousOn fun v hv ↦ mem_closedBall_sub_mul_of_mem_Icc hb hbδ hv
  have heq : (fun v ↦ g v * f (y - v * b)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun v ↦ g v * f (y - v * b)) := by
    ext v; by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, hg_supp v hv, zero_mul]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_g * M_f))
    (hg_meas.aestronglyMeasurable.restrict.mul
      (hf_cont_on.aestronglyMeasurable measurableSet_Icc)) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine .of_forall fun v hv ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hMg v) (hMf _ (mem_closedBall_sub_mul_of_mem_Icc hb hbδ hv))
    (abs_nonneg _) ((abs_nonneg (g 0)).trans (hMg 0))

/-- Change of variables `u = y - v * b` for smoothing kernel convolution on `ℝ`. -/
lemma integral_kernel_mul_density_eq (g f : ℝ → ℝ) {y b : ℝ} (hb : 0 < b) :
    ∫ u, b⁻¹ * g ((y - u) / b) * f u = ∫ v, g v * f (y - v * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have h1 : (fun v ↦ g v * f (y - v * b)) = fun v ↦ g (b⁻¹ * (b * v)) * f (y - b * v) := by
    ext v; congr 2; · field_simp
    · ring
  rw [h1, Measure.integral_comp_mul_left (fun z ↦ g (b⁻¹ * z) * f (y - z)) b,
    abs_of_pos (inv_pos.mpr hb), smul_eq_mul,
    ← integral_sub_left_eq_self (fun u ↦ g (b⁻¹ * u) * f (y - u)) volume y,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [sub_sub_cancel, div_eq_inv_mul]; ring

private lemma uniqueDiffOn_uIcc_of_ne {a b : ℝ} (hab : a ≠ b) : UniqueDiffOn ℝ (Set.uIcc a b) := by
  rcases hab.lt_or_gt with hlt | hgt
  · rw [Set.uIcc_of_le hlt.le]; exact uniqueDiffOn_Icc hlt
  · rw [Set.uIcc_of_ge hgt.le]; exact uniqueDiffOn_Icc hgt

private lemma uIcc_sub_mul_subset_closedBall {y δ b v : ℝ} (hb : 0 < b) (hbδ : b ≤ δ)
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    Set.uIcc y (y - v * b) ⊆ Metric.closedBall y δ := by
  have hy0 : y ∈ Set.Icc (y - δ) (y + δ) := by
    rw [← Real.closedBall_eq_Icc]; exact Metric.mem_closedBall_self (hb.le.trans hbδ)
  have hyv : y - v * b ∈ Set.Icc (y - δ) (y + δ) := by
    rw [← Real.closedBall_eq_Icc]; exact mem_closedBall_sub_mul_of_mem_Icc hb hbδ hv
  rw [Real.closedBall_eq_Icc]; exact Set.uIcc_subset_Icc hy0 hyv

private lemma iteratedDerivWithin_uIcc_eq {g : ℝ → ℝ} {y δ b v z : ℝ} {n k : ℕ}
    (hb : 0 < b) (hbδ : b ≤ δ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (hvb : v ≠ 0)
    (hkn : k ≤ n) (hg : ContDiffOn ℝ n g (Metric.ball y (2 * δ)))
    (hz : z ∈ Set.uIcc y (y - v * b)) :
    iteratedDerivWithin k g (Set.uIcc y (y - v * b)) z = iteratedDeriv k g z := by
  have hy_ne : y ≠ y - v * b := by
    intro h; exact mul_ne_zero hvb hb.ne' (sub_eq_self.mp h.symm)
  have hsub_closed := uIcc_sub_mul_subset_closedBall (y := y) hb hbδ hv
  have hsub_open : Metric.closedBall y δ ⊆ Metric.ball y (2 * δ) :=
    Metric.closedBall_subset_ball (by linarith [hb.trans_le hbδ])
  have hz_open : z ∈ Metric.ball y (2 * δ) := hsub_open (hsub_closed hz)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc_of_ne hy_ne)
    ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hz_open)).of_le (Nat.cast_le.mpr hkn)) hz

private lemma taylor_secondOrder_lagrange_bound {g : ℝ → ℝ} {y δ b v η : ℝ}
    (hb : 0 < b) (hbδ : b ≤ δ) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hg : ContDiffOn ℝ 2 g (Metric.ball y (2 * δ)))
    (hη : ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 g u - iteratedDeriv 2 g y| ≤ η) :
    |(g (y - v * b) - g y) -
        (-deriv g y * v * b + (1 / 2) * iteratedDeriv 2 g y * v ^ 2 * b ^ 2)| ≤
      (1 / 2) * η * v ^ 2 * b ^ 2 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hy_ne : y ≠ y - v * b := by
    intro h; exact mul_ne_zero hv0 hb.ne' (sub_eq_self.mp h.symm)
  have hsub_closed := uIcc_sub_mul_subset_closedBall (y := y) hb hbδ hv
  have hsub_open : Set.uIcc y (y - v * b) ⊆ Metric.ball y (2 * δ) :=
    hsub_closed.trans (Metric.closedBall_subset_ball (by linarith [hb.trans_le hbδ]))
  have hg_uIcc : ContDiffOn ℝ 2 g (Set.uIcc y (y - v * b)) := hg.mono hsub_open
  have hdiff1 : DifferentiableOn ℝ (iteratedDerivWithin 1 g (Set.uIcc y (y - v * b)))
      (Set.uIoo y (y - v * b)) :=
    (hg_uIcc.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_uIcc_of_ne hy_ne)).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange hy_ne (hg_uIcc.of_le (by norm_num))
    hdiff1
  have hξ_uIcc : ξ ∈ Set.uIcc y (y - v * b) := Set.Ioo_subset_Icc_self hξ_mem
  have hy_uIcc : y ∈ Set.uIcc y (y - v * b) := Set.left_mem_uIcc
  have hd1 : iteratedDerivWithin 1 g (Set.uIcc y (y - v * b)) y = deriv g y := by
    rw [iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 (by norm_num) hg hy_uIcc, iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 g (Set.uIcc y (y - v * b)) ξ = iteratedDeriv 2 g ξ :=
    iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 le_rfl hg hξ_uIcc
  have htaylor1 : taylorWithinEval g 1 (Set.uIcc y (y - v * b)) y (y - v * b) =
      g y - deriv g y * v * b := by
    rw [taylorWithinEval_succ]
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, Finset.range_one, hd1]
    ring
  rw [htaylor1, hd2] at hlag
  have hdiff_eq : (g (y - v * b) - g y) -
      (-deriv g y * v * b + (1 / 2) * iteratedDeriv 2 g y * v ^ 2 * b ^ 2) =
      (1 / 2) * (iteratedDeriv 2 g ξ - iteratedDeriv 2 g y) * v ^ 2 * b ^ 2 := by
    have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
    rw [hfac] at hlag
    linarith [show iteratedDeriv 2 g ξ * (y - v * b - y) ^ (1 + 1) / 2 =
      (1 / 2) * iteratedDeriv 2 g ξ * v ^ 2 * b ^ 2 by ring]
  rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg v), abs_of_nonneg (sq_nonneg b)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hη ξ (hsub_closed hξ_uIcc)) (by norm_num)) (sq_nonneg v))
    (sq_nonneg b)

/-- Fourth-order Lagrange Taylor remainder bound for `g (y - v * b) - g y`. -/
lemma taylor_fourthOrder_lagrange_bound {g : ℝ → ℝ} {y δ b v η : ℝ}
    (hb : 0 < b) (hbδ : b ≤ δ) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hg : ContDiffOn ℝ 4 g (Metric.ball y (2 * δ)))
    (hη : ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 4 g u - iteratedDeriv 4 g y| ≤ η) :
    |(g (y - v * b) - g y) -
        (-deriv g y * v * b + (1 / 2) * iteratedDeriv 2 g y * v ^ 2 * b ^ 2 -
          (1 / 6) * iteratedDeriv 3 g y * v ^ 3 * b ^ 3 +
          (1 / 24) * iteratedDeriv 4 g y * v ^ 4 * b ^ 4)| ≤
      (1 / 24) * η * v ^ 4 * b ^ 4 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hy_ne : y ≠ y - v * b := by
    intro h; exact mul_ne_zero hv0 hb.ne' (sub_eq_self.mp h.symm)
  have hsub_closed := uIcc_sub_mul_subset_closedBall (y := y) hb hbδ hv
  have hsub_open : Set.uIcc y (y - v * b) ⊆ Metric.ball y (2 * δ) :=
    hsub_closed.trans (Metric.closedBall_subset_ball (by linarith [hb.trans_le hbδ]))
  have hg_uIcc : ContDiffOn ℝ 4 g (Set.uIcc y (y - v * b)) := hg.mono hsub_open
  have hdiff3 : DifferentiableOn ℝ (iteratedDerivWithin 3 g (Set.uIcc y (y - v * b)))
      (Set.uIoo y (y - v * b)) :=
    (hg_uIcc.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_uIcc_of_ne hy_ne)).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange hy_ne (hg_uIcc.of_le (by norm_num))
    hdiff3
  have hξ_uIcc : ξ ∈ Set.uIcc y (y - v * b) := Set.Ioo_subset_Icc_self hξ_mem
  have hy_uIcc : y ∈ Set.uIcc y (y - v * b) := Set.left_mem_uIcc
  have hd1 : iteratedDerivWithin 1 g (Set.uIcc y (y - v * b)) y = deriv g y := by
    rw [iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 (by norm_num) hg hy_uIcc, iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 g (Set.uIcc y (y - v * b)) y = iteratedDeriv 2 g y :=
    iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 (by norm_num) hg hy_uIcc
  have hd3 : iteratedDerivWithin 3 g (Set.uIcc y (y - v * b)) y = iteratedDeriv 3 g y :=
    iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 (by norm_num) hg hy_uIcc
  have hd4 : iteratedDerivWithin 4 g (Set.uIcc y (y - v * b)) ξ = iteratedDeriv 4 g ξ :=
    iteratedDerivWithin_uIcc_eq hb hbδ hv hv0 le_rfl hg hξ_uIcc
  have htaylor3 : taylorWithinEval g 3 (Set.uIcc y (y - v * b)) y (y - v * b) =
      g y - deriv g y * v * b + (1 / 2) * iteratedDeriv 2 g y * v ^ 2 * b ^ 2 -
        (1 / 6) * iteratedDeriv 3 g y * v ^ 3 * b ^ 3 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ]
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, Finset.range_one, hd1, hd2, hd3]
    ring
  rw [htaylor3, hd4] at hlag
  have hdiff_eq : (g (y - v * b) - g y) -
      (-deriv g y * v * b + (1 / 2) * iteratedDeriv 2 g y * v ^ 2 * b ^ 2 -
        (1 / 6) * iteratedDeriv 3 g y * v ^ 3 * b ^ 3 +
        (1 / 24) * iteratedDeriv 4 g y * v ^ 4 * b ^ 4) =
      (1 / 24) * (iteratedDeriv 4 g ξ - iteratedDeriv 4 g y) * v ^ 4 * b ^ 4 := by
    have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hlag
    linarith [show iteratedDeriv 4 g ξ * (y - v * b - y) ^ (3 + 1) / 24 =
      (1 / 24) * iteratedDeriv 4 g ξ * v ^ 4 * b ^ 4 by ring]
  rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 4),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 4)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hη ξ (hsub_closed hξ_uIcc)) (by norm_num)) (by positivity))
    (by positivity)

/-- Second-order Parzen--Rosenblatt conditional density Taylor expansion (lines 345, 760--766):
for a symmetric second-order kernel $K_0$ and conditional density $f(x, \cdot)$ uniformly $C^2$
near $y$ for $x \in U$,
$$\int_{\mathbb{R}} b^{-1} K_0\!\left(\frac{y - u}{b}\right) f(x, u)\,\mathrm{d}u - f(x, y) =
\frac{1}{2} \partial_y^2 f(x, y) \left(\int_{\mathbb{R}} v^2 K_0(v)\,\mathrm{d}v\right) b^2 +
\mathrm{rem}_2(x, b),$$
with uniform bound $|\mathrm{rem}_2(x, b)| \le M (\int v^2 K_0(v)\,\mathrm{d}v) b^2$ on
$U \times (0, \delta]$ and locally uniform $o(b^2)$ decay near $(\chi, y)$ whenever
$\partial_y^2 f$ is continuous at $(\chi, y)$. -/
theorem condDensityRemainder_secondOrder {E : Type*} [NormedAddCommGroup E]
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} {U : Set E} {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ U, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ U, ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y)) :
    ∃ rem₂ : E → ℝ → ℝ,
      (∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
        (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y =
          (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 + rem₂ x b) ∧
      (∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
        |rem₂ x b| ≤ M * (∫ v, v ^ 2 * K₀ v) * b ^ 2) ∧
      (∀ ε > 0, ∃ δ₀ > 0, δ₀ ≤ δ ∧
        ∀ x ∈ U, ‖x - χ‖ ≤ δ₀ → ∀ b, 0 < b → b ≤ δ₀ →
          |rem₂ x b| ≤ ε * (∫ v, v ^ 2 * K₀ v) * b ^ 2) := by
  let poly₂ : E → ℝ → ℝ → ℝ := fun x b v ↦
    -deriv (f x) y * v * b + (1 / 2) * iteratedDeriv 2 (f x) y * v ^ 2 * b ^ 2
  let rem₂ : E → ℝ → ℝ := fun x b ↦
    ∫ v, K₀ v * ((f x (y - v * b) - f x y) - poly₂ x b v)
  have hsub_open : Metric.closedBall y δ ⊆ Metric.ball y (2 * δ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hK₀_bdd : ∃ M₀, ∀ t, |K₀ t| ≤ M₀ :=
    ⟨hK₀.exists_le.choose, fun t ↦ by
      rw [abs_of_nonneg (hK₀.2.1 t)]; exact hK₀.exists_le.choose_spec.2 t⟩
  have hbound_eta : ∀ x ∈ U, ∀ b, 0 < b → b ≤ δ → ∀ η ≥ 0,
      (∀ u ∈ Metric.closedBall y b,
        |iteratedDeriv 2 (f x) u - iteratedDeriv 2 (f x) y| ≤ η) →
      (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y =
        (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 + rem₂ x b ∧
      |rem₂ x b| ≤ (1 / 2) * η * (∫ v, v ^ 2 * K₀ v) * b ^ 2 := by
    intro x hxU b hb hbδ η hη hη_bdd
    have hf_cont : ContinuousOn (f x) (Metric.closedBall y δ) :=
      (hf_smooth x hxU).continuousOn.mono hsub_open
    have hcov := integral_kernel_mul_density_eq K₀ (f x) (y := y) hb
    have hi_shift := integrable_kernel_mul_density_shift hK₀.1 hK₀.measurable hK₀_bdd
      hb hbδ hf_cont
    have hi_const : Integrable (fun v ↦ K₀ v * f x y) volume := hK₀.integrable.mul_const (f x y)
    have hi_lin : Integrable (fun v ↦ K₀ v * (-deriv (f x) y * v * b)) volume := by
      have heq : (fun v ↦ K₀ v * (-deriv (f x) y * v * b)) =
          fun v ↦ (-deriv (f x) y * b) * (v * K₀ v) := by ext v; ring
      rw [heq]; exact (hK₀.integrable_pow_mul 1 |>.congr (.of_forall fun v ↦ by simp)).const_mul _
    have hi_quad : Integrable (fun v ↦ K₀ v * ((1 / 2) * iteratedDeriv 2 (f x) y * v ^ 2 * b ^ 2))
        volume := by
      have heq : (fun v ↦ K₀ v * ((1 / 2) * iteratedDeriv 2 (f x) y * v ^ 2 * b ^ 2)) =
          fun v ↦ ((1 / 2) * iteratedDeriv 2 (f x) y * b ^ 2) * (v ^ 2 * K₀ v) := by ext v; ring
      rw [heq]; exact (hK₀.integrable_pow_mul 2).const_mul _
    have hi_poly : Integrable (fun v ↦ K₀ v * poly₂ x b v) volume := by
      have heq : (fun v ↦ K₀ v * poly₂ x b v) =
          fun v ↦ K₀ v * (-deriv (f x) y * v * b) +
            K₀ v * ((1 / 2) * iteratedDeriv 2 (f x) y * v ^ 2 * b ^ 2) := by
        ext v; dsimp [poly₂]; ring
      rw [heq]; exact hi_lin.add hi_quad
    have hpoly_int : ∫ v, K₀ v * poly₂ x b v =
        (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 := by
      have heq : (fun v ↦ K₀ v * poly₂ x b v) =
          fun v ↦ (-deriv (f x) y * b) * (v * K₀ v) +
            ((1 / 2) * iteratedDeriv 2 (f x) y * b ^ 2) * (v ^ 2 * K₀ v) := by
        ext v; dsimp [poly₂]; ring
      have hi1 : Integrable (fun v ↦ (-deriv (f x) y * b) * (v * K₀ v)) volume := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hi_lin
      have hi2 : Integrable (fun v ↦ ((1 / 2) * iteratedDeriv 2 (f x) y * b ^ 2) * (v ^ 2 * K₀ v))
          volume := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hi_quad
      rw [heq, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        hK₀.integral_mul_eq_zero, mul_zero, zero_add]
      ring
    refine ⟨?_, ?_⟩
    · have hcongr : (fun v ↦ K₀ v * ((f x (y - v * b) - f x y) - poly₂ x b v)) =
          fun v ↦ ((fun w ↦ K₀ w * f x (y - w * b)) - (fun w ↦ K₀ w * f x y)) v -
            K₀ v * poly₂ x b v := by
        ext v; simp only [Pi.sub_apply]; ring
      dsimp [rem₂]
      rw [hcov, hcongr, integral_sub (hi_shift.sub hi_const) hi_poly]
      simp only [Pi.sub_apply]
      rw [integral_sub hi_shift hi_const, integral_mul_const, hK₀.integral_eq_one, one_mul,
        hpoly_int]
      ring
    · have hdom : Integrable (fun v ↦ ((1 / 2) * η * b ^ 2) * (v ^ 2 * K₀ v)) volume :=
        (hK₀.integrable_pow_mul 2).const_mul _
      have hf_smooth_b : ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * b)) :=
        (hf_smooth x hxU).mono (Metric.ball_subset_ball (by linarith))
      calc |rem₂ x b|
          ≤ ∫ v, |K₀ v * ((f x (y - v * b) - f x y) - poly₂ x b v)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun v ↦ K₀ v * ((f x (y - v * b) - f x y) - poly₂ x b v))
        _ ≤ ∫ v, ((1 / 2) * η * b ^ 2) * (v ^ 2 * K₀ v) := by
            refine integral_mono ((hi_shift.sub hi_const).sub hi_poly |>.congr
              (.of_forall fun v ↦ by simp only [Pi.sub_apply]; ring)).norm hdom fun v ↦ ?_
            rw [abs_mul, abs_of_nonneg (hK₀.2.1 v)]
            by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
            · calc K₀ v * |(f x (y - v * b) - f x y) - poly₂ x b v|
                  ≤ K₀ v * ((1 / 2) * η * v ^ 2 * b ^ 2) :=
                    mul_le_mul_of_nonneg_left
                      (taylor_secondOrder_lagrange_bound hb le_rfl hv hf_smooth_b hη_bdd)
                      (hK₀.2.1 v)
                _ = ((1 / 2) * η * b ^ 2) * (v ^ 2 * K₀ v) := by ring
            · rw [hK₀.1 v hv, zero_mul, mul_zero]; positivity
        _ = (1 / 2) * η * (∫ v, v ^ 2 * K₀ v) * b ^ 2 := by
            rw [integral_const_mul]; ring
  have h2M : ∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
      ∀ u ∈ Metric.closedBall y b, |iteratedDeriv 2 (f x) u - iteratedDeriv 2 (f x) y| ≤ 2 * M :=
    fun x hxU b _ hbδ u hu ↦ by
      have htri := abs_sub_le (iteratedDeriv 2 (f x) u) 0 (iteratedDeriv 2 (f x) y)
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith [htri, hf_d2_bdd x hxU u (Metric.closedBall_subset_closedBall hbδ hu),
        hf_d2_bdd x hxU y (Metric.mem_closedBall_self hδ.le)]
  refine ⟨rem₂,
    fun x hxU b hb hbδ ↦ (hbound_eta x hxU b hb hbδ (2 * M) (by positivity)
      (h2M x hxU b hb hbδ)).1,
    fun x hxU b hb hbδ ↦
      ((hbound_eta x hxU b hb hbδ (2 * M) (by positivity) (h2M x hxU b hb hbδ)).2).trans_eq
        (by ring),
    fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hf_d2_cont ε hε
  let δ₀ : ℝ := min δ (r / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (half_pos hr_pos)
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun x hxU hxχ b hb hbδ₀ ↦ ?_⟩
  have hbδ : b ≤ δ := hbδ₀.trans (min_le_left _ _)
  have hη_bdd : ∀ u ∈ Metric.closedBall y b,
      |iteratedDeriv 2 (f x) u - iteratedDeriv 2 (f x) y| ≤ 2 * ε := by
    intro u hu
    have hu0 : dist u y ≤ δ₀ := (Metric.mem_closedBall.mp hu).trans hbδ₀
    have hxu : dist (x, u) (χ, y) < r := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm]
      exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)),
        hu0.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))⟩
    have hxy : dist (x, y) (χ, y) < r := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
      exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)), hr_pos⟩
    have h1 := hr_bound hxu
    have h2 := hr_bound hxy
    rw [Real.dist_eq] at h1 h2
    linarith [abs_sub_le (iteratedDeriv 2 (f x) u) (iteratedDeriv 2 (f χ) y)
      (iteratedDeriv 2 (f x) y), abs_sub_comm (iteratedDeriv 2 (f χ) y) (iteratedDeriv 2 (f x) y)]
  exact ((hbound_eta x hxU b hb hbδ (2 * ε) (by positivity) hη_bdd).2).trans_eq (by ring)

end CondDensityTaylor

end Papers.arxiv_2511_16389
