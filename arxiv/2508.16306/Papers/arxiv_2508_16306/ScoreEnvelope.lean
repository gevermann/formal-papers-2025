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

public import Papers.arxiv_2508_16306.ScoreFPE

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Gaussian Convolution Majorants and Higher-Order Score Partials (`arXiv:2508.16306v1`)

This module introduces the Gaussian-convolved data density `convGaussPDF`, proves its Lebesgue
integrability and uniform polynomial-moment domination on compact time intervals `[a, b] ⊂ (0, ∞)`,
defines the posterior third moment `posteriorCubeMoment`, and derives the explicit integral and
quotient-rule representations for `∂_k ∂_j ∂_i q_t`, `(∇ s_r)_{ij}`, and `∂_k ∂_j s_{r,i}`.

## Main declarations

* `Papers.arxiv_2508_16306.convGaussPDF`,
  `Papers.arxiv_2508_16306.integrable_convGaussPDF`,
  `Papers.arxiv_2508_16306.integral_convGaussPDF`: Gaussian-convolved data majorant density.
* `Papers.arxiv_2508_16306.norm_pow_mul_gaussPDF_le_conv`,
  `Papers.arxiv_2508_16306.rescaledDensity_mul_posterior_pow_le`: uniform `L¹(volume)` kernel and
  posterior moment domination on `[a, b] ⊂ (0, ∞)`.
* `Papers.arxiv_2508_16306.posteriorCubeMoment`,
  `Papers.arxiv_2508_16306.one_le_posteriorCubeMoment`,
  `Papers.arxiv_2508_16306.rescaledDensity_mul_posteriorCubeMoment_rpow_le`: posterior cubic
  polynomial envelope.
* `Papers.arxiv_2508_16306.coordDeriv_three_rescaledDensity_eq_integral`,
  `Papers.arxiv_2508_16306.rescaledScoreJacobian_eq_coordDeriv_div_sub`,
  `Papers.arxiv_2508_16306.coordDeriv_two_rescaledScore_eq`: higher spatial partial identities.

## Source correspondence

* `main.tex`, regularity infrastructure supporting Appendix A
  (`Lemma A.11`–`Lemma A.18`, lines 725–1018).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-- Gaussian-convolved data density `z ↦ ∫ y, gaussPDF d w y z ∂pData` at variance `w > 0`. -/
def convGaussPDF {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (w : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, gaussPDF d w y z ∂pData

/-- Definitional unfolding of `convGaussPDF`. -/
theorem convGaussPDF_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (w : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    convGaussPDF pData w z = ∫ y, gaussPDF d w y z ∂pData := by
  rfl

/-- `convGaussPDF` is pointwise nonnegative for `w > 0`. -/
theorem convGaussPDF_nonneg {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    {w : ℝ} (hw : 0 < w) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ convGaussPDF pData w z :=
  integral_nonneg fun y ↦ (gaussPDF_pos hw y z).le

private theorem integrable_gaussPDF_left {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {w : ℝ} (hw : 0 < w) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussPDF d w y z) pData := by
  have hcont : Continuous fun y ↦ gaussPDF d w y z := by
    simp_rw [gaussPDF_def]; fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi * w) ^ (-(d : ℝ) / 2)) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussPDF_pos hw y z).le, gaussPDF_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private theorem lintegral_convGaussPDF {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {w : ℝ} (hw : 0 < w) :
    ∫⁻ z, ENNReal.ofReal (convGaussPDF pData w z) = 1 := by
  have hcont : Continuous (Function.uncurry fun z y : EuclideanSpace ℝ (Fin d) ↦
      gaussPDF d w y z) := by
    have : (Function.uncurry fun z y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d w y z) =
        fun p ↦ (2 * Real.pi * w) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * w)) :=
      funext fun p ↦ gaussPDF_def d w p.2 p.1
    rw [this]; fun_prop
  have hmeas : Measurable (Function.uncurry fun z y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussPDF d w y z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hstep1 : ∀ z, ENNReal.ofReal (convGaussPDF pData w z) =
      ∫⁻ y, ENNReal.ofReal (gaussPDF d w y z) ∂pData := fun z ↦ by
    rw [convGaussPDF_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussPDF_left pData hw z)
      (Filter.Eventually.of_forall fun y ↦ (gaussPDF_pos hw y z).le)]
  simp_rw [hstep1]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ z, ENNReal.ofReal (gaussPDF d w y z) = 1 := fun y ↦ by
    have hint : Integrable (fun z ↦ gaussPDF d w y z) volume := by
      simp_rw [gaussPDF_eq_heatKernel]
      exact (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
        (by positivity : 0 < w / 2)).comp_sub_right y
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ (gaussPDF_pos hw y z).le)]
    have hval : ∫ z, gaussPDF d w y z = 1 := by
      simp_rw [gaussPDF_eq_heatKernel]
      rw [integral_sub_right_eq_self (TauCeti.heatKernel (w / 2)) y,
        TauCeti.integral_heatKernel (by positivity)]
    rw [hval, ENNReal.ofReal_one]
  simp_rw [hinner]
  simp

/-- `convGaussPDF pData w` is Lebesgue-integrable on `ℝ^d` for any `w > 0`. -/
theorem integrable_convGaussPDF {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {w : ℝ} (hw : 0 < w) :
    Integrable (convGaussPDF pData w) volume := by
  have hcont : Continuous (Function.uncurry fun y z : EuclideanSpace ℝ (Fin d) ↦
      gaussPDF d w y z) := by
    have : (Function.uncurry fun y z : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d w y z) =
        fun p ↦ (2 * Real.pi * w) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖p.2 - p.1‖ ^ 2 / (2 * w)) :=
      funext fun p ↦ gaussPDF_def d w p.1 p.2
    rw [this]; fun_prop
  have hmeas : StronglyMeasurable (convGaussPDF pData w) := by
    change StronglyMeasurable fun z ↦
      ∫ y, (Function.uncurry fun y z ↦ gaussPDF d w y z) (y, z) ∂pData
    exact hcont.stronglyMeasurable.integral_prod_left
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun z ↦ convGaussPDF_nonneg pData hw z),
    lintegral_convGaussPDF pData hw]
  exact ENNReal.one_lt_top

/-- Total Lebesgue integral `∫ z, convGaussPDF pData w z = 1` for `w > 0`. -/
theorem integral_convGaussPDF {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {w : ℝ} (hw : 0 < w) :
    ∫ z, convGaussPDF pData w z = 1 := by
  have hint := integrable_convGaussPDF pData hw
  have h := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z ↦ convGaussPDF_nonneg pData hw z)
  rw [lintegral_convGaussPDF pData hw] at h
  have hnonneg : 0 ≤ ∫ z, convGaussPDF pData w z :=
    integral_nonneg fun z ↦ convGaussPDF_nonneg pData hw z
  simpa [ENNReal.toReal_ofReal hnonneg] using congrArg ENNReal.toReal h

/-- Uniform Gaussian kernel domination on `[v_a, v_b] ⊂ (0, ∞)` by `gaussPDF d (2 * v_b)`. -/
theorem norm_pow_mul_gaussPDF_le_conv {d : ℕ} {v_a v_b : ℝ} (hva : 0 < v_a) (hvb : v_a ≤ v_b)
    (N : ℕ) :
    ∃ M ≥ 0, ∀ v ∈ Icc v_a v_b, ∀ y z : EuclideanSpace ℝ (Fin d),
      (1 + ‖y - z‖) ^ N * gaussPDF d v y z ≤ M * gaussPDF d (2 * v_b) y z := by
  have hvb_pos : 0 < v_b := lt_of_lt_of_le hva hvb
  let C : ℝ := (2 * Real.pi * (2 * v_b)) ^ (-(d : ℝ) / 2) *
    ((N.factorial : ℝ) / Real.sqrt (2 * (2 * v_b))⁻¹ ^ N *
      Real.exp (Real.sqrt (2 * (2 * v_b))⁻¹ + 1 / 4))
  refine ⟨(2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) * C,
    by positivity, fun v hv y z ↦ ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hva hv.1
  have hpref : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos, hv.1]) (by positivity))
  have hexp : Real.exp (-‖z - y‖ ^ 2 / (2 * v)) ≤ Real.exp (-‖z - y‖ ^ 2 / (2 * v_b)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hv.2])
  have hsplit : Real.exp (-‖z - y‖ ^ 2 / (2 * v_b)) =
      (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) *
        gaussPDF d (2 * v_b) y z * gaussPDF d (2 * v_b) y z := by
    rw [gaussPDF_def]
    have hpow : (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) *
        ((2 * Real.pi * (2 * v_b)) ^ (-(d : ℝ) / 2) *
          (2 * Real.pi * (2 * v_b)) ^ (-(d : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      have h0 : (d : ℝ) + (-(d : ℝ) / 2 + -(d : ℝ) / 2) = 0 := by ring
      rw [h0, Real.rpow_zero]
    have he : Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b))) *
        Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b))) = Real.exp (-‖z - y‖ ^ 2 / (2 * v_b)) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc
      Real.exp (-‖z - y‖ ^ 2 / (2 * v_b))
        = 1 * (Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b))) *
            Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b)))) := by rw [one_mul, he]
      _ = ((2 * Real.pi * (2 * v_b)) ^ (d : ℝ) *
            ((2 * Real.pi * (2 * v_b)) ^ (-(d : ℝ) / 2) *
              (2 * Real.pi * (2 * v_b)) ^ (-(d : ℝ) / 2))) *
            (Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b))) *
              Real.exp (-‖z - y‖ ^ 2 / (2 * (2 * v_b)))) := by rw [hpow]
      _ = _ := by ring
  have hgauss : gaussPDF d v y z ≤
      (2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) *
        gaussPDF d (2 * v_b) y z * gaussPDF d (2 * v_b) y z := by
    rw [gaussPDF_def]
    calc
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * v))
        ≤ (2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * v_b)) :=
          mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hsplit]; ring
  have hpoly := norm_pow_mul_gaussPDF_le (d := d) (v := 2 * v_b) (by positivity) N y z
  calc
    (1 + ‖y - z‖) ^ N * gaussPDF d v y z
      ≤ (1 + ‖y - z‖) ^ N *
          ((2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) *
            gaussPDF d (2 * v_b) y z * gaussPDF d (2 * v_b) y z) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = ((2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * (2 * Real.pi * (2 * v_b)) ^ (d : ℝ)) *
          ((1 + ‖y - z‖) ^ N * gaussPDF d (2 * v_b) y z) * gaussPDF d (2 * v_b) y z := by ring
    _ ≤ ((2 * Real.pi * v_a) ^ (-(d : ℝ) / 2) * (2 * Real.pi * (2 * v_b)) ^ (d : ℝ) * C) *
          gaussPDF d (2 * v_b) y z := by
        refine mul_le_mul_of_nonneg_right ?_ (gaussPDF_pos (by positivity) y z).le
        exact mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Monotonicity of `rescaledVariance t = e^{2t} - 1`. -/
theorem rescaledVariance_mono {s t : ℝ} (h : s ≤ t) :
    rescaledVariance s ≤ rescaledVariance t := by
  rw [rescaledVariance_def, rescaledVariance_def]
  linarith [Real.exp_le_exp.mpr (by linarith : 2 * s ≤ 2 * t)]

/-- Uniform domination of `q_t(z) * (∫ (1 + ‖y - z‖)^N ∂P(dy | z))^k` on `[a, b] ⊂ (0, ∞)` by
`M * convGaussPDF pData (2 * rescaledVariance b) z`. -/
theorem rescaledDensity_mul_posterior_pow_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (N k : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      rescaledDensity pData t z *
          (∫ y, (1 + ‖y - z‖) ^ N ∂posteriorMeasure pData t z) ^ k ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
  obtain ⟨M, hM0, hM⟩ := norm_pow_mul_gaussPDF_le_conv (d := d)
    (rescaledVariance_pos ha) (rescaledVariance_mono hab) (N * k)
  refine ⟨M, hM0, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht_pos z
  have hvb_pos : 0 < rescaledVariance b := rescaledVariance_pos (lt_of_lt_of_le ha hab)
  have hf_int : Integrable (fun y ↦ (1 + ‖y - z‖) ^ N) (posteriorMeasure pData t z) :=
    integrable_posteriorMeasure_of_poly_growth pData ht_pos z (by fun_prop) zero_le_one
      fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]
  have hfk_int : Integrable (fun y ↦ ((1 + ‖y - z‖) ^ N) ^ k) (posteriorMeasure pData t z) := by
    simp_rw [← pow_mul]
    exact integrable_posteriorMeasure_of_poly_growth pData ht_pos z (by fun_prop) zero_le_one
      fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]
  have hjensen : (∫ y, (1 + ‖y - z‖) ^ N ∂posteriorMeasure pData t z) ^ k ≤
      ∫ y, (1 + ‖y - z‖) ^ (N * k) ∂posteriorMeasure pData t z := by
    simpa [pow_mul] using (convexOn_pow k).map_integral_le (continuous_pow k).continuousOn
      isClosed_Ici (Filter.Eventually.of_forall fun y ↦ Set.mem_Ici.mpr (by positivity))
      hf_int hfk_int
  have hmul_eq : rescaledDensity pData t z *
      ∫ y, (1 + ‖y - z‖) ^ (N * k) ∂posteriorMeasure pData t z =
      ∫ y, (1 + ‖y - z‖) ^ (N * k) * gaussPDF d (rescaledVariance t) y z ∂pData := by
    rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (rescaledDensity_pos pData ht_pos z).ne', one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp [smul_eq_mul, mul_comm])
  have hint_lhs : Integrable (fun y ↦ (1 + ‖y - z‖) ^ (N * k) *
      gaussPDF d (rescaledVariance t) y z) pData := by
    have hcont : Continuous fun y ↦ (1 + ‖y - z‖) ^ (N * k) *
        gaussPDF d (rescaledVariance t) y z := by
      simp_rw [gaussPDF_def]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) *
        (((N * k).factorial : ℝ) / Real.sqrt (2 * rescaledVariance t)⁻¹ ^ (N * k) *
          Real.exp (Real.sqrt (2 * rescaledVariance t)⁻¹ + 1 / 4)))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (gaussPDF_pos (rescaledVariance_pos ht_pos) y z).le)]
    exact norm_pow_mul_gaussPDF_le (rescaledVariance_pos ht_pos) (N * k) y z
  have hint_rhs : Integrable (fun y ↦ M * gaussPDF d (2 * rescaledVariance b) y z) pData :=
    (integrable_gaussPDF_left pData (by positivity) z).const_mul M
  calc
    rescaledDensity pData t z *
        (∫ y, (1 + ‖y - z‖) ^ N ∂posteriorMeasure pData t z) ^ k
      ≤ rescaledDensity pData t z *
          ∫ y, (1 + ‖y - z‖) ^ (N * k) ∂posteriorMeasure pData t z :=
        mul_le_mul_of_nonneg_left hjensen (rescaledDensity_nonneg pData t z)
    _ = ∫ y, (1 + ‖y - z‖) ^ (N * k) * gaussPDF d (rescaledVariance t) y z ∂pData := hmul_eq
    _ ≤ ∫ y, M * gaussPDF d (2 * rescaledVariance b) y z ∂pData :=
        integral_mono hint_lhs hint_rhs fun y ↦
          hM (rescaledVariance t) ⟨rescaledVariance_mono ht.1, rescaledVariance_mono ht.2⟩ y z
    _ = M * convGaussPDF pData (2 * rescaledVariance b) z := by
        rw [integral_const_mul, convGaussPDF_def]

/-- Posterior third moment `∫ y, (1 + ‖y - z‖)^3 ∂P(dy | z)` providing a unified pointwise
polynomial envelope for derivatives of `q_t` and `s_r(t, z)`. -/
def posteriorCubeMoment {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, (1 + ‖y - z‖) ^ 3 ∂posteriorMeasure pData t z

/-- Definitional unfolding of `posteriorCubeMoment`. -/
theorem posteriorCubeMoment_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    posteriorCubeMoment pData t z = ∫ y, (1 + ‖y - z‖) ^ 3 ∂posteriorMeasure pData t z := by
  rfl

/-- Lower bound `1 ≤ posteriorCubeMoment pData t z` for `t > 0`. -/
theorem one_le_posteriorCubeMoment {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    1 ≤ posteriorCubeMoment pData t z := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  rw [posteriorCubeMoment_def]
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂posteriorMeasure pData t z := by
    simp
  nth_rw 1 [h1]
  refine integral_mono (integrable_const 1)
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) (C := 1) (N := 3)
      zero_le_one fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]) fun y ↦ ?_
  have : (1 : ℝ) ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
  exact one_le_pow₀ this

/-- Uniform domination of `q_t(z) * (posteriorCubeMoment pData t z) ^ p` for any real `p ≥ 0`. -/
theorem rescaledDensity_mul_posteriorCubeMoment_rpow_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℝ} (_hp : 0 ≤ p) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ p ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
  obtain ⟨M, hM0, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 ⌈p⌉₊
  refine ⟨M, hM0, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have h1 : 1 ≤ posteriorCubeMoment pData t z := one_le_posteriorCubeMoment pData ht_pos z
  have hrpow : (posteriorCubeMoment pData t z) ^ p ≤ (posteriorCubeMoment pData t z) ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
  exact (mul_le_mul_of_nonneg_left hrpow (rescaledDensity_nonneg pData t z)).trans
    (by simpa [posteriorCubeMoment_def] using hM t ht z)

private theorem hasFDerivAt_gaussPDF_local {d : ℕ} {v : ℝ} (hv : 0 < v)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussPDF d v y)
      (innerSL ℝ ((gaussPDF d v y z * v⁻¹) • (y - z))) z := by
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - y‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (z - y))) z := by
    refine (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y z)).congr_fderiv
      ?_
    ext h; simp
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w - y‖ ^ 2 / (2 * v))
      (innerSL ℝ (v⁻¹ • (y - z))) z := by
    have hfn : (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w - y‖ ^ 2 / (2 * v)) =
        fun w ↦ (2 * v)⁻¹ * (-(‖w - y‖ ^ 2)) := by
      ext w; ring
    rw [hfn]
    refine ((hnorm.neg).const_mul (2 * v)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_sub_left, smul_eq_mul]
    have hv_ne : v ≠ 0 := hv.ne'
    field_simp; ring
  have hfn : gaussPDF d v y =
      fun w ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖w - y‖ ^ 2 / (2 * v)) :=
    funext fun w ↦ gaussPDF_def d v y w
  rw [hfn]
  refine ((((Real.hasDerivAt_exp _).comp_hasFDerivAt z harg).const_mul
    ((2 * Real.pi * v) ^ (-(d : ℝ) / 2)))).congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private theorem coordDeriv_two_gaussPDF_local {d : ℕ} {v : ℝ} (hv : 0 < v) (i j : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (coordDeriv i (gaussPDF d v y)) z =
      gaussPDF d v y z *
        ((v⁻¹ * (y i - z i)) * (v⁻¹ * (y j - z j)) -
          v⁻¹ * (if j = i then (1 : ℝ) else 0)) := by
  let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y i - u i))
      (-v⁻¹ • proj_i) z := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y i - u i)) =
        fun u ↦ v⁻¹ * y i - v⁻¹ * proj_i u :=
      funext fun u ↦ by simp [proj_i, EuclideanSpace.inner_single_left, mul_sub]
    rw [hfn]
    convert (hasFDerivAt_const (v⁻¹ * y i) z).sub (proj_i.hasFDerivAt.const_mul v⁻¹) using 1
    ext h; simp [proj_i, EuclideanSpace.inner_single_left]
  have h1 : coordDeriv i (gaussPDF d v y) =
      fun u ↦ gaussPDF d v y u * (v⁻¹ * (y i - u i)) := funext fun u ↦ by
    rw [coordDeriv_def, (hasFDerivAt_gaussPDF_local hv y u).fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_assoc]
  rw [h1, coordDeriv_def, ((hasFDerivAt_gaussPDF_local hv y z).fun_mul hlin).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, proj_i,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
    PiLp.smul_apply, PiLp.sub_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp; ring
  · simp [hij.symm]; ring

private theorem coordDeriv_three_gaussPDF {d : ℕ} {v : ℝ} (hv : 0 < v) (i j k : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d v y))) z =
      gaussPDF d v y z *
        ((v⁻¹ * (y i - z i)) * (v⁻¹ * (y j - z j)) * (v⁻¹ * (y k - z k)) -
          v⁻¹ * ((if j = i then (1 : ℝ) else 0) * (v⁻¹ * (y k - z k)) +
            (if k = i then (1 : ℝ) else 0) * (v⁻¹ * (y j - z j)) +
            (if k = j then (1 : ℝ) else 0) * (v⁻¹ * (y i - z i)))) := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun m ↦ innerSL ℝ (EuclideanSpace.single m (1 : ℝ))
  have hlin : ∀ m : Fin d, ∀ w : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m))
        (-v⁻¹ • proj m) w := fun m w ↦ by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m)) =
        fun u ↦ v⁻¹ * y m - v⁻¹ * proj m u :=
      funext fun u ↦ by simp [proj, EuclideanSpace.inner_single_left, mul_sub]
    rw [hfn]
    convert (hasFDerivAt_const (v⁻¹ * y m) w).sub ((proj m).hasFDerivAt.const_mul v⁻¹) using 1
    ext h; simp [proj, EuclideanSpace.inner_single_left]
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (v⁻¹ * (y i - w i)) * (v⁻¹ * (y j - w j)) - v⁻¹ * (if j = i then (1 : ℝ) else 0))
      ((v⁻¹ * (y i - z i)) • (-v⁻¹ • proj j) +
        (v⁻¹ * (y j - z j)) • (-v⁻¹ • proj i)) z := by
    simpa [add_comm] using
      ((hlin i z).fun_mul (hlin j z)).sub_const (v⁻¹ * (if j = i then (1 : ℝ) else 0))
  rw [show coordDeriv j (coordDeriv i (gaussPDF d v y)) =
        fun w ↦ gaussPDF d v y w *
          ((v⁻¹ * (y i - w i)) * (v⁻¹ * (y j - w j)) -
            v⁻¹ * (if j = i then (1 : ℝ) else 0)) from
      funext (coordDeriv_two_gaussPDF_local hv i j y),
    coordDeriv_def, ((hasFDerivAt_gaussPDF_local hv y z).fun_mul hP).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, proj,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
    PiLp.smul_apply, PiLp.sub_apply]
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik
    · simp; ring
    · simp [hik.symm]; ring
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, hij.symm]; ring
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hij.symm]; ring
      · simp [hij.symm, hik.symm, hjk.symm]; ring

/-- Integral formula for the third spatial partial `∂_k ∂_j ∂_i q_t(z)` via differentiation under
the data integral. -/
theorem coordDeriv_three_rescaledDensity_eq_integral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z =
      ∫ y, gaussPDF d (rescaledVariance t) y z *
        (((rescaledVariance t)⁻¹ * (y i - z i)) *
          ((rescaledVariance t)⁻¹ * (y j - z j)) *
          ((rescaledVariance t)⁻¹ * (y k - z k)) -
          (rescaledVariance t)⁻¹ *
            ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)) +
              (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)) +
              (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i)))) ∂pData := by
  obtain ⟨G, hG, hG_eq, hG_bdd⟩ :=
    exists_norm_iteratedFDeriv_clamped_le (d := d) (a := t / 2) (b := t + 1)
      (by linarith) (by linarith)
  choose C hC using hG_bdd
  have ht_mem : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
  let K1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ G q ei
  let K2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ K1 q ej
  have hK1_sm : ContDiff ℝ ∞ K1 :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hK2_sm : ContDiff ℝ ∞ K2 :=
    (hK1_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdir_bound : ∀ (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin d))
      (m : ℕ), ContDiff ℝ ∞ F → ‖v‖ = 1 →
      ∀ q, ‖iteratedFDeriv ℝ m (fun r ↦ fderiv ℝ F r v) q‖ ≤
        ‖iteratedFDeriv ℝ (m + 1) F q‖ := by
    intro F v m hF hv1 q
    let ev : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [ev, hv1] using L.le_opNorm v
    have hcomp : iteratedFDeriv ℝ m (ev ∘ fderiv ℝ F) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ F) q) :=
      ev.iteratedFDeriv_comp_left (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
        (by simp)
    change ‖iteratedFDeriv ℝ m (ev ∘ fderiv ℝ F) q‖ ≤ _
    rw [hcomp]
    calc
      ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ F) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ F) q‖ :=
          ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) F q‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (m + 1) F q‖ := one_mul _
  have hei1 : ‖ei‖ = 1 := by simp [ei, Prod.norm_def]
  have hej1 : ‖ej‖ = 1 := by simp [ej, Prod.norm_def]
  have hK2_0 : ∀ q, ‖K2 q‖ ≤ C 2 := fun q ↦ by
    have h0 := hdir_bound K1 ej 0 hK1_sm hej1 q
    have h1 := hdir_bound G ei 1 hG hei1 q
    simpa [K2, norm_iteratedFDeriv_zero] using h0.trans (h1.trans (hC 2 q))
  have hK2_1 : ∀ q, ‖fderiv ℝ K2 q‖ ≤ C 3 := fun q ↦ by
    have h0 := hdir_bound K1 ej 1 hK1_sm hej1 q
    have h1 := hdir_bound G ei 2 hG hei1 q
    have hfd : ‖fderiv ℝ K2 q‖ = ‖iteratedFDeriv ℝ 1 K2 q‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ K2), norm_iteratedFDeriv_fderiv]
    rw [hfd]
    exact h0.trans (h1.trans (hC 3 q))
  obtain ⟨hQ2_fd, hK2_int⟩ := fderiv_clamped_integral pData (hK2_sm.of_le (by simp)) hK2_0 hK2_1
    (t, z)
  let inr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hG_gauss : ∀ y w, G ((t, w) + (0, -y)) = gaussPDF d (rescaledVariance t) y w := fun y w ↦ by
    have hadd : (t, w) + (0, -y) = (t, w - y) := by ext <;> simp [sub_eq_add_neg]
    rw [hadd, hG_eq t ht_mem (w - y), gaussPDF_def, gaussPDF_def, sub_zero]
  have hK1_gauss : ∀ y w, K1 ((t, w) + (0, -y)) =
      coordDeriv i (gaussPDF d (rescaledVariance t) y) w := fun y w ↦ by
    have hfd : HasFDerivAt (fun u ↦ G ((t, u) + (0, -y)))
        ((fderiv ℝ G ((t, w) + (0, -y))).comp inr) w := by
      have h1 : HasFDerivAt G (fderiv ℝ G ((t, w) + (0, -y))) ((t, -y) + inr w) := by
        convert (hG.differentiable (by simp) _).hasFDerivAt using 1
        ext <;> simp [inr, add_comm]
      have hfn : (fun u ↦ G ((t, u) + (0, -y))) = fun u ↦ G ((t, -y) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr, add_comm]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (t, -y))
    rw [show gaussPDF d (rescaledVariance t) y = fun u ↦ G ((t, u) + (0, -y)) from
      (funext (hG_gauss y)).symm, coordDeriv_def, hfd.fderiv]
    simp [K1, ei, inr]
  have hK2_gauss : ∀ y w, K2 ((t, w) + (0, -y)) =
      coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y)) w := fun y w ↦ by
    have hfd : HasFDerivAt (fun u ↦ K1 ((t, u) + (0, -y)))
        ((fderiv ℝ K1 ((t, w) + (0, -y))).comp inr) w := by
      have h1 : HasFDerivAt K1 (fderiv ℝ K1 ((t, w) + (0, -y))) ((t, -y) + inr w) := by
        convert (hK1_sm.differentiable (by simp) _).hasFDerivAt using 1
        ext <;> simp [inr, add_comm]
      have hfn : (fun u ↦ K1 ((t, u) + (0, -y))) = fun u ↦ K1 ((t, -y) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr, add_comm]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (t, -y))
    rw [show coordDeriv i (gaussPDF d (rescaledVariance t) y) = fun u ↦ K1 ((t, u) + (0, -y)) from
      (funext (hK1_gauss y)).symm, coordDeriv_def, hfd.fderiv]
    simp [K2, ej, inr]
  have hcd2_eq : coordDeriv j (coordDeriv i (rescaledDensity pData t)) =
      fun w ↦ ∫ y, K2 ((t, w) + (0, -y)) ∂pData := funext fun w ↦ by
    rw [(rescaledDensity_partials_eq_integral pData ht w).2.2 i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hK2_gauss y w, coordDeriv_two_gaussPDF_local hv i j y w]
  have hQ2_spatial : HasFDerivAt (fun w ↦ ∫ y, K2 ((t, w) + (0, -y)) ∂pData)
      ((∫ y, fderiv ℝ (fun r ↦ K2 (r + (0, -y))) (t, z) ∂pData).comp inr) z := by
    have heq_tz : (t, z) = (t, 0) + inr z := Prod.ext (by simp [inr]) (by simp [inr])
    have h1 : HasFDerivAt (fun q ↦ ∫ y, K2 (q + (0, -y)) ∂pData)
        (∫ y, fderiv ℝ (fun r ↦ K2 (r + (0, -y))) (t, z) ∂pData) ((t, 0) + inr z) :=
      heq_tz ▸ hQ2_fd
    have hfn : (fun w ↦ ∫ y, K2 ((t, w) + (0, -y)) ∂pData) =
        fun w ↦ (fun q ↦ ∫ y, K2 (q + (0, -y)) ∂pData) ((t, 0) + inr w) :=
      funext fun w ↦ congrArg (fun q ↦ ∫ y, K2 (q + (0, -y)) ∂pData)
        (Prod.ext (by simp [inr]) (by simp [inr]))
    rw [hfn]; exact h1.comp z (inr.hasFDerivAt.const_add (t, 0))
  rw [hcd2_eq, coordDeriv_def, hQ2_spatial.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply hK2_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hfd_y : HasFDerivAt (fun w ↦ K2 ((t, w) + (0, -y)))
      ((fderiv ℝ (fun r ↦ K2 (r + (0, -y))) (t, z)).comp inr) z := by
    have hdiff_y : DifferentiableAt ℝ (fun r ↦ K2 (r + (0, -y))) (t, z) :=
      ((hK2_sm.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, z)
    have heq_tz : (t, z) = (t, 0) + inr z := Prod.ext (by simp [inr]) (by simp [inr])
    have h1 : HasFDerivAt (fun r ↦ K2 (r + (0, -y)))
        (fderiv ℝ (fun r ↦ K2 (r + (0, -y))) (t, z)) ((t, 0) + inr z) :=
      heq_tz ▸ hdiff_y.hasFDerivAt
    have hfn : (fun w ↦ K2 ((t, w) + (0, -y))) =
        fun w ↦ (fun r ↦ K2 (r + (0, -y))) ((t, 0) + inr w) :=
      funext fun w ↦ congrArg (fun r ↦ K2 (r + (0, -y)))
        (Prod.ext (by simp [inr]) (by simp [inr]))
    rw [hfn]; exact h1.comp (g := fun r ↦ K2 (r + (0, -y))) z (inr.hasFDerivAt.const_add (t, 0))
  rw [← coordDeriv_three_gaussPDF hv i j k y z,
    show coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y)) =
      fun w ↦ K2 ((t, w) + (0, -y)) from (funext (hK2_gauss y)).symm,
    coordDeriv_def, hfd_y.fderiv, ContinuousLinearMap.comp_apply]

private lemma hasFDerivAt_fun_div_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg)
  have hmul := hf.fun_mul hinv
  have hfn : (fun w ↦ f w * (g w)⁻¹) = fun w ↦ f w / g w :=
    funext fun w ↦ (div_eq_mul_inv _ _).symm
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp; ring

/-- Quotient-rule formula expressing `∇_j s_r(t, z)_i` via `∂_j ∂_i q_t / q_t` and `s_r`. -/
theorem rescaledScoreJacobian_eq_coordDeriv_div_sub {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScoreJacobian pData t z i j =
      coordDeriv j (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z -
        rescaledScore pData t z i * rescaledScore pData t z j := by
  have hq_sm := contDiff_rescaledDensity pData ht
  have hq1_sm := contDiff_coordDeriv_of_contDiff hq_sm i
  have hsr_eq : (fun w ↦ rescaledScore pData t w i) =
      fun w ↦ coordDeriv i (rescaledDensity pData t) w / rescaledDensity pData t w :=
    funext fun w ↦ by
      rw [coordDeriv_rescaledDensity pData ht i w,
        mul_div_cancel_left₀ _ (rescaledDensity_pos pData ht w).ne']
  rw [rescaledScoreJacobian_apply, hsr_eq, coordDeriv_def,
    (hasFDerivAt_fun_div_local ((hq1_sm.differentiable (by simp) z).hasFDerivAt)
      ((hq_sm.differentiable (by simp) z).hasFDerivAt)
      (rescaledDensity_pos pData ht z).ne').fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul,
    ← coordDeriv_def, coordDeriv_rescaledDensity pData ht i z,
    coordDeriv_rescaledDensity pData ht j z]
  have hq_ne := (rescaledDensity_pos pData ht z).ne'
  field_simp

/-- Second spatial partial of `s_r(t, ·)_i` expressed in terms of `∂^α q_t / q_t` (`|α| ≤ 3`). -/
theorem coordDeriv_two_rescaledScore_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z =
      coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
          rescaledDensity pData t z -
        rescaledScore pData t z k *
          (coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
            rescaledDensity pData t z) -
        rescaledScoreJacobian pData t z i k * rescaledScore pData t z j -
        rescaledScore pData t z i * rescaledScoreJacobian pData t z j k := by
  have hq_sm := contDiff_rescaledDensity pData ht
  have hq1_sm := contDiff_coordDeriv_of_contDiff hq_sm i
  have hq2_sm := contDiff_coordDeriv_of_contDiff hq1_sm j
  have hcd_j : ∀ w, coordDeriv j (fun u ↦ rescaledScore pData t u i) w =
      coordDeriv j (coordDeriv i (rescaledDensity pData t)) w / rescaledDensity pData t w -
        rescaledScore pData t w i * rescaledScore pData t w j := fun w ↦ by
    rw [← rescaledScoreJacobian_apply, rescaledScoreJacobian_eq_coordDeriv_div_sub pData ht i j w]
  have hdiv : HasFDerivAt
      (fun w ↦ coordDeriv j (coordDeriv i (rescaledDensity pData t)) w /
        rescaledDensity pData t w) _ z :=
    hasFDerivAt_fun_div_local ((hq2_sm.differentiable (by simp) z).hasFDerivAt)
      ((hq_sm.differentiable (by simp) z).hasFDerivAt)
      (rescaledDensity_pos pData ht z).ne'
  have hprod : HasFDerivAt
      (fun w ↦ rescaledScore pData t w i * rescaledScore pData t w j) _ z :=
    ((contDiff_rescaledScore_coord pData ht i).differentiable (by simp) z).hasFDerivAt.fun_mul
      ((contDiff_rescaledScore_coord pData ht j).differentiable (by simp) z).hasFDerivAt
  rw [show coordDeriv j (fun u ↦ rescaledScore pData t u i) = _ from funext hcd_j,
    coordDeriv_def, (hdiv.fun_sub hprod).fderiv]
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, ← coordDeriv_def,
    ← rescaledScoreJacobian_apply, coordDeriv_rescaledDensity pData ht k z]
  have hq_ne := (rescaledDensity_pos pData ht z).ne'
  field_simp; ring

end Papers.arxiv_2508_16306
