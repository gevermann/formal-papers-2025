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

public import Papers.arxiv_2508_16306.PosteriorTweedie

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Linear Growth, Smooth Cutoff Flows, and Global Probability Flow ODEs (`arXiv:2508.16306v1`)

Global well-posedness and `C^∞`-diffeomorphism properties of the rescaled and forward OU
Probability Flow ODEs for any probability measure `pData` on `EuclideanSpace ℝ (Fin d)` without
moment assumptions (`main.tex`, Eqs. `\eqref{eq:fode}` and
`\eqref{rescaled_back_ode}`, Lemma A.5).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Section 1: Linear Growth of `rescaledScore` and `rescaledPFODEField` -/

private lemma rescaledVariance_mono {s t : ℝ} (hst : s ≤ t) :
    rescaledVariance s ≤ rescaledVariance t := by
  rw [rescaledVariance_def, rescaledVariance_def]
  linarith [Real.exp_le_exp.mpr (by linarith : 2 * s ≤ 2 * t)]

private lemma exists_closedBall_measure_ge_half {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] :
    ∃ R₀ : ℝ, 0 < R₀ ∧ (1 / 2 : ℝ) ≤ pData.real (Metric.closedBall 0 R₀) := by
  have hmono : Monotone (fun n : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) :=
    fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have htend : Tendsto (fun n : ℕ ↦ pData (Metric.closedBall 0 n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Metric.iUnion_closedBall_nat (0 : EuclideanSpace ℝ (Fin d)),
      measure_univ] using tendsto_measure_iUnion_atTop (μ := pData) hmono
  obtain ⟨N, hN⟩ :=
    (htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  refine ⟨((N + 1 : ℕ) : ℝ), by positivity, ?_⟩
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N ⊆
      Metric.closedBall 0 ((N + 1 : ℕ) : ℝ) :=
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.le_succ N)
  rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal by norm_num, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top pData _) (hN.le.trans (measure_mono hsub))

private lemma rescaledDensity_ge_of_closedBall {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t R₀ : ℝ} (ht : 0 < t) (hR₀ : (1 / 2 : ℝ) ≤ pData.real (Metric.closedBall 0 R₀))
    (z : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖z‖ + R₀) ^ 2 / (2 * rescaledVariance t)) ≤
      rescaledDensity pData t z := by
  let v := rescaledVariance t; have hv := rescaledVariance_pos ht
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R₀
  let c : ℝ := (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ + R₀) ^ 2 / (2 * v))
  have hint : Integrable (fun y ↦ gaussPDF d v y z) pData :=
    (integrable_isotropicGaussianPDFReal_left pData hv 1 z).congr
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [one_smul]; exact isotropicGaussianPDFReal_eq hv y z)
  have hpt : ∀ y ∈ B₀, c ≤ gaussPDF d v y z := fun y hy ↦ by
    have hyR : ‖y‖ ≤ R₀ := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hy
    have hsq : ‖z - y‖ ^ 2 ≤ (‖z‖ + R₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z y).trans (by linarith)) 2
    rw [gaussPDF_def]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
      (by positivity)
  have hset : pData.real B₀ * c ≤ ∫ y in B₀, gaussPDF d v y z ∂pData := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top pData B₀))
      hint.integrableOn measurableSet_closedBall hpt
  have hfull : ∫ y in B₀, gaussPDF d v y z ∂pData ≤ rescaledDensity pData t z := by
    rw [rescaledDensity_def]
    refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun y ↦
      (gaussPDF_pos hv y z).le)).trans_eq (integral_congr_ae ?_)
    exact Filter.Eventually.of_forall fun y ↦ (isotropicGaussianPDFReal_eq hv y z).symm
  calc (1 / 2 : ℝ) * (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ + R₀) ^ 2 / (2 * v))
      = (1 / 2 : ℝ) * c := by ring
    _ ≤ pData.real B₀ * c := mul_le_mul_of_nonneg_right hR₀ (by positivity)
    _ ≤ rescaledDensity pData t z := hset.trans hfull

private lemma mul_exp_neg_sq_le_inv_sqrt {c r : ℝ} (hc : 0 < c) :
    r * Real.exp (-(c * r ^ 2)) ≤ 1 / Real.sqrt c := by
  have hsc := Real.sqrt_pos.mpr hc
  have h1 := Real.add_one_le_exp ((Real.sqrt c * r) ^ 2)
  have h0 : 0 ≤ (Real.sqrt c * r - 1 / 2) ^ 2 := sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hc.le] at h1; rw [sub_sq, mul_pow, Real.sq_sqrt hc.le] at h0
  rw [le_div_iff₀ hsc, Real.exp_neg]
  have hmul : Real.sqrt c * r * (Real.exp (c * r ^ 2))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  exact hmul.trans_eq' (by ring)

/-- Uniform linear spatial growth of `rescaledScore pData t` on any compact positive time
interval `[a, b] ⊂ (0, ∞)` for an arbitrary probability measure `pData`. -/
theorem exists_linear_growth_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d), ‖rescaledScore pData t z‖ ≤ A * ‖z‖ + B := by
  obtain ⟨R₀, hR₀_pos, hR₀_meas⟩ := exists_closedBall_measure_ge_half pData
  have hva := rescaledVariance_pos ha; have hvb := rescaledVariance_pos (ha.trans_le hab)
  let c₀ : ℝ := 3 / (8 * rescaledVariance b); have hc₀ : 0 < c₀ := by positivity
  let tailC : ℝ := 2 / Real.sqrt c₀
  refine ⟨2 * (rescaledVariance a)⁻¹, (rescaledVariance a)⁻¹ * (2 * R₀ + tailC),
    by positivity, by positivity, fun t ht z ↦ ?_⟩
  have ht_pos := ha.trans_le ht.1; have hv_pos := rescaledVariance_pos ht_pos
  have hva_le := rescaledVariance_mono ht.1; have hvb_ge := rescaledVariance_mono ht.2
  have hq_pos := rescaledDensity_pos pData ht_pos z
  let μ := posteriorMeasure pData t z
  have := isProbabilityMeasure_posteriorMeasure pData ht_pos z
  have hint_norm : Integrable (fun y ↦ ‖y - z‖) μ :=
    integrable_posteriorMeasure_of_poly_growth pData ht_pos z (by fun_prop) (C := 1) (N := 1)
      zero_le_one fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _), one_mul, pow_one]; linarith
  have hscore_le : ‖rescaledScore pData t z‖ ≤ (rescaledVariance t)⁻¹ * ∫ y, ‖y - z‖ ∂μ := by
    rw [rescaledScore_eq_posterior_expectation pData ht_pos z, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    exact Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  let Aset : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y - z‖ ≤ 2 * (‖z‖ + R₀)}
  have hA_meas : MeasurableSet Aset := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hsplit := integral_add_compl hA_meas hint_norm
  have hA_le : ∫ y in Aset, ‖y - z‖ ∂μ ≤ 2 * ‖z‖ + 2 * R₀ := by
    have h1 := setIntegral_mono_on hint_norm.integrableOn
      (integrableOn_const (hs := measure_ne_top μ Aset)) hA_meas fun _ hy ↦ hy
    rw [setIntegral_const, smul_eq_mul] at h1
    nlinarith [norm_nonneg z, (measureReal_le_one : μ.real Aset ≤ 1)]
  let fAc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z) *
      Asetᶜ.indicator (fun w ↦ ‖w - z‖) y
  have hAc_pt : ∀ y, 0 ≤ fAc y ∧ fAc y ≤ tailC := fun y ↦ by
    by_cases hy : y ∈ Asetᶜ
    · dsimp only [fAc]; rw [indicator_of_mem hy]
      refine ⟨mul_nonneg (div_nonneg (gaussPDF_pos hv_pos y z).le hq_pos.le) (norm_nonneg _), ?_⟩
      have hgt : 2 * (‖z‖ + R₀) < ‖y - z‖ := by
        change ¬ ‖y - z‖ ≤ 2 * (‖z‖ + R₀) at hy; linarith
      have hsq : (3 / 4 : ℝ) * ‖y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 - (‖z‖ + R₀) ^ 2 := by
        nlinarith [norm_nonneg z, hR₀_pos]
      have hden := rescaledDensity_ge_of_closedBall pData ht_pos hR₀_meas z
      have hpref : (2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
      have hexp : Real.exp (-‖z - y‖ ^ 2 / (2 * rescaledVariance t)) /
          Real.exp (-(‖z‖ + R₀) ^ 2 / (2 * rescaledVariance t)) ≤
          Real.exp (-(c₀ * ‖y - z‖ ^ 2)) := by
        rw [← Real.exp_sub, Real.exp_le_exp, norm_sub_rev z y]
        calc -‖y - z‖ ^ 2 / (2 * rescaledVariance t) -
              (-(‖z‖ + R₀) ^ 2 / (2 * rescaledVariance t))
            = -((‖y - z‖ ^ 2 - (‖z‖ + R₀) ^ 2) / (2 * rescaledVariance t)) := by ring
          _ ≤ -((‖y - z‖ ^ 2 - (‖z‖ + R₀) ^ 2) / (2 * rescaledVariance b)) :=
              neg_le_neg (div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith))
          _ ≤ -(((3 / 4 : ℝ) * ‖y - z‖ ^ 2) / (2 * rescaledVariance b)) :=
              neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
          _ = -(c₀ * ‖y - z‖ ^ 2) := by simp only [c₀]; ring
      have hratio : gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z ≤
          2 * Real.exp (-(c₀ * ‖y - z‖ ^ 2)) := by
        refine (div_le_div_of_nonneg_left (gaussPDF_pos hv_pos y z).le (by positivity) hden).trans
          ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hexp zero_le_two))
        rw [gaussPDF_def]; field_simp
      calc gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z * ‖y - z‖
          ≤ 2 * (‖y - z‖ * Real.exp (-(c₀ * ‖y - z‖ ^ 2))) :=
            (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans_eq (by ring)
        _ ≤ 2 * (1 / Real.sqrt c₀) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_sq_le_inv_sqrt hc₀) zero_le_two
        _ = tailC := by simp only [tailC]; ring
    · dsimp only [fAc]; rw [indicator_of_notMem hy, mul_zero]; exact ⟨le_rfl, by positivity⟩
  have hAc_meas : Measurable fAc :=
    ((by simp_rw [gaussPDF_def]; fun_prop :
        Continuous fun y ↦ gaussPDF d (rescaledVariance t) y z).measurable.div_const _).mul
      ((by fun_prop : Measurable fun w ↦ ‖w - z‖).indicator hA_meas.compl)
  have hAc_int : Integrable fAc pData :=
    Integrable.of_bound hAc_meas.aestronglyMeasurable tailC (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hAc_pt y).1]; exact (hAc_pt y).2)
  have hAc_le : ∫ y in Asetᶜ, ‖y - z‖ ∂μ ≤ tailC := by
    have hAc_eq : ∫ y in Asetᶜ, ‖y - z‖ ∂μ = ∫ y, fAc y ∂pData := by
      rw [← integral_indicator hA_meas.compl, integral_posteriorMeasure_eq pData ht_pos z,
        smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [fAc]; rw [smul_eq_mul, div_eq_inv_mul]; ring)
    rw [hAc_eq]
    exact (integral_mono hAc_int (integrable_const tailC) fun y ↦ (hAc_pt y).2).trans_eq (by
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul])
  calc ‖rescaledScore pData t z‖
      ≤ (rescaledVariance t)⁻¹ * (2 * ‖z‖ + (2 * R₀ + tailC)) :=
        hscore_le.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv_pos.le))
    _ ≤ (rescaledVariance a)⁻¹ * (2 * ‖z‖ + (2 * R₀ + tailC)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hva hva_le) (by have := norm_nonneg z; positivity)
    _ = 2 * (rescaledVariance a)⁻¹ * ‖z‖ + (rescaledVariance a)⁻¹ * (2 * R₀ + tailC) := by ring

/-- Uniform linear spatial growth of `rescaledPFODEField pData t` on `[a, b] ⊂ (0, ∞)`. -/
theorem exists_linear_growth_rescaledPFODEField {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
        ‖rescaledPFODEField pData t z‖ ≤ A * ‖z‖ + B := by
  obtain ⟨As, Bs, _, _, hbound⟩ := exists_linear_growth_rescaledScore pData ha hab
  refine ⟨Real.exp (2 * b) * As, Real.exp (2 * b) * Bs, by positivity, by positivity,
    fun t ht z ↦ ?_⟩
  rw [rescaledPFODEField_apply, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (2 * t) * ‖rescaledScore pData t z‖
      ≤ Real.exp (2 * b) * (As * ‖z‖ + Bs) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2])) (hbound t ht z) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = Real.exp (2 * b) * As * ‖z‖ + Real.exp (2 * b) * Bs := by ring

/-! ### Section 2: Bump-Cutoff Smooth Vector Field and Flow Identification -/

private def cutoffBump (d : ℕ) (R : ℝ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩

/-- Spatially truncated rescaled Probability Flow ODE vector field
`χ_R(z) • rescaledPFODEField pData t z`, equal to `rescaledPFODEField` on `closedBall 0 R` and
vanishing outside `ball 0 (max R 1 + 1)`. -/
def cutoffPFODEField {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (R t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (cutoffBump d R z) • rescaledPFODEField pData t z

theorem cutoffPFODEField_eq_of_norm_le {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (t : ℝ) {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ R) :
    cutoffPFODEField pData R t z = rescaledPFODEField pData t z := by
  have hmem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (cutoffBump d R).rIn := by
    simpa only [cutoffBump, Metric.mem_closedBall, dist_zero_right] using hz.trans (le_max_left R 1)
  rw [cutoffPFODEField, (cutoffBump d R).one_of_mem_closedBall hmem, one_smul]

theorem cutoffPFODEField_eq_zero_of_le_norm {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (t : ℝ) {z : EuclideanSpace ℝ (Fin d)} (hz : max R 1 + 1 ≤ ‖z‖) :
    cutoffPFODEField pData R t z = 0 := by
  have hdist : (cutoffBump d R).rOut ≤ dist z 0 := by
    simpa only [cutoffBump, dist_zero_right] using hz
  rw [cutoffPFODEField, (cutoffBump d R).zero_of_le_dist hdist, zero_smul]

theorem norm_cutoffPFODEField_le {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (R t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖cutoffPFODEField pData R t z‖ ≤ ‖rescaledPFODEField pData t z‖ := by
  rw [cutoffPFODEField, norm_smul, Real.norm_of_nonneg (cutoffBump d R).nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoffBump d R).le_one

private lemma contDiffOn_cutoffPFODEField_uncurry {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] (R : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (cutoffPFODEField pData R))
      {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} := by
  rw [show Function.uncurry (cutoffPFODEField pData R) = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (cutoffBump d R p.2) • (-Real.exp (2 * p.1) • rescaledScore pData p.1 p.2) from
    by ext ⟨t, z⟩ i; simp [cutoffPFODEField, rescaledPFODEField_apply]]
  exact ((cutoffBump d R).contDiff.comp contDiff_snd).contDiffOn.smul
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).neg.contDiffOn.smul
      (contDiffOn_rescaledScore pData))

theorem contDiff_cutoffPFODEField {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (cutoffPFODEField pData R t) := by
  rw [show cutoffPFODEField pData R t = fun z ↦
      (cutoffBump d R z) • (-Real.exp (2 * t) • rescaledScore pData t z) from
    by ext z; simp [cutoffPFODEField, rescaledPFODEField_apply]]
  exact (cutoffBump d R).contDiff.smul
    ((contDiff_const (c := -Real.exp (2 * t))).smul (contDiff_rescaledScore pData ht))

theorem continuousOn_iteratedFDeriv_cutoffPFODEField {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (R : ℝ) {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (cutoffPFODEField pData R p.1) p.2) (Icc a b ×ˢ univ) := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | 0 < p.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  let emb := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let G := Function.uncurry (cutoffPFODEField pData R)
  have hG := contDiffOn_cutoffPFODEField_uncurry pData R
  let L (n : ℕ) := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := EuclideanSpace ℝ (Fin d)) (fun _ : Fin n ↦ emb)
  have hiter_eq : ∀ p ∈ U,
      iteratedFDeriv ℝ k (cutoffPFODEField pData R p.1) p.2 = L k (iteratedFDeriv ℝ k G p) := by
    intro ⟨t, z⟩ (ht : 0 < t)
    induction k generalizing z with
    | zero => ext m; simp [L, G, Function.uncurry]
    | succ k ih =>
      ext m
      have hfn : iteratedFDeriv ℝ k (cutoffPFODEField pData R t) =
          L k ∘ iteratedFDeriv ℝ k G ∘ Prod.mk t := funext ih
      have hd_G : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) (t, z) :=
        ((hG.contDiffAt (hU.mem_nhds ht)).iteratedFDeriv_right (m := 1)
          (by simp)).differentiableAt one_ne_zero
      have hderiv := ((L k).hasFDerivAt.comp z
        (hd_G.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z))).fderiv
      rw [iteratedFDeriv_succ_apply_left, hfn, hderiv]
      simp only [L, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_succ_apply_left]
      rfl
  exact (((L k).continuous.comp_continuousOn
    (ContinuousOn.continuousOn_iteratedFDeriv hG hU (by simp))).congr hiter_eq).mono
      fun _ hp ↦ ha.trans_le hp.1.1

theorem continuousOn_cutoffPFODEField {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Function.uncurry (cutoffPFODEField pData R)) (Icc a b ×ˢ univ) :=
  (contDiffOn_cutoffPFODEField_uncurry pData R).continuousOn.mono fun _ hp ↦ ha.trans_le hp.1.1

theorem exists_norm_iteratedFDeriv_cutoffPFODEField_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (R : ℝ) {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (cutoffPFODEField pData R t) z‖ ≤ M := by
  let Kset := Icc a b ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1 + 2)
  have hcomp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 (max R 1 + 2))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_iteratedFDeriv_cutoffPFODEField pData R (b := b) ha k).norm.mono
      (prod_mono_right (subset_univ _)))
  refine ⟨max M 0, le_max_right M 0, fun t ht z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1 + 2)
  · exact (Real.le_norm_self _).trans ((hM (t, z) ⟨ht, hz⟩).trans (le_max_left M 0))
  · have hlt : max R 1 + 2 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hev : cutoffPFODEField pData R t =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
      have h1 : ‖z - w‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hw
      exact cutoffPFODEField_eq_zero_of_le_norm pData t (by linarith [norm_sub_norm_le z w])
    have h0 : iteratedFDeriv ℝ k (cutoffPFODEField pData R t) z = 0 := by
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => ext; simp
      | succ m =>
        rw [show (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun _ ↦ 0 from rfl,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply]
    rw [h0, norm_zero]; exact le_max_right M 0

theorem exists_norm_fderiv_cutoffPFODEField_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (cutoffPFODEField pData R t) z‖ ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_iteratedFDeriv_cutoffPFODEField_le pData R (b := b) ha 1
  exact ⟨K, hK, fun t ht z ↦ by simpa only [norm_iteratedFDeriv_one] using hbound t ht z⟩

private lemma hasDerivAt_of_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ)) {x₀ : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_eq : ∀ s ∈ Icc a b, γ s = x₀ + ∫ τ in t₀..s, F τ (γ τ)) :
    ∀ s ∈ Ioo a b, HasDerivAt γ (F s (γ s)) s := fun s hs ↦ by
  have hab := ht₀.1.trans ht₀.2
  have hg_cont : Continuous fun τ ↦ F (projIcc a b hab τ) (γ (projIcc a b hab τ)) :=
    (hF_cont.comp (continuousOn_id.prodMk hγ_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hab))) fun τ ↦ (projIcc _ _ hab τ).2
  have hprim := (hg_cont.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add x₀
  simp only [projIcc_of_mem hab (Ioo_subset_Icc_self hs)] at hprim
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
  rw [hγ_eq u hu]
  exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
    simp only [projIcc_of_mem hab (uIcc_subset_Icc ht₀ hu hτ)])

private lemma norm_lt_gronwall_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {a b c d t₀ r A B : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcd : Icc c d ⊆ Icc a b) (ht₀ : t₀ ∈ Icc c d)
    (hgrowth : ∀ s ∈ Ioo c d, ∀ x, ‖F s x‖ ≤ A * ‖x‖ + B)
    {ψ : ℝ → E} (hψ_cont : ContinuousOn ψ (Icc c d)) (hψ0 : ‖ψ t₀‖ ≤ r)
    (hψ_deriv : ∀ s ∈ Ioo c d, HasDerivAt ψ (F s (ψ s)) s) :
    ∀ s ∈ Icc c d, ‖ψ s‖ < gronwallBound r A B (b - a) + 1 := fun s hs ↦ by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀ hψ_cont hψ_deriv hψ0
    (fun u hu ↦ hgrowth u hu (ψ u)) s hs
  have hs_ab := hcd hs; have ht₀_ab := hcd ht₀
  have habs : |s - t₀| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hs_ab.1, ht₀_ab.2], by linarith [hs_ab.2, ht₀_ab.1]⟩
  linarith [gronwallBound_mono hr hB hA habs]

/-- Identification of `rescaledPFFlow` on `[a, b] × closedBall 0 r` with the globally smooth,
bounded-derivative flow `ODE.nonautFlow (cutoffPFODEField pData R) a b`. -/
theorem rescaledPFFlow_eq_cutoffFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) :
    ∃ R K : ℝ, r + 1 ≤ R ∧ 0 ≤ K ∧
      ContinuousOn (Function.uncurry (cutoffPFODEField pData R)) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ ∞ (cutoffPFODEField pData R t)) ∧
      (∀ k : ℕ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (cutoffPFODEField pData R p.1) p.2) (Icc a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ z, ‖fderiv ℝ (cutoffPFODEField pData R t) z‖ ≤ K) ∧
      (∀ t ∈ Icc a b, ∀ x y,
        ‖cutoffPFODEField pData R t x - cutoffPFODEField pData R t y‖ ≤ K * ‖x - y‖) ∧
      (∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z₀ ∈ Metric.closedBall 0 r,
        ‖ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z₀ t‖ < R ∧
        rescaledPFFlow pData t₀ t z₀ =
          ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z₀ t) := by
  obtain ⟨A, B, hA, hB, hgrowth⟩ := exists_linear_growth_rescaledPFODEField pData ha hab
  let R : ℝ := gronwallBound r A B (b - a) + 1
  have hR_ge : r + 1 ≤ R := by
    have h0 : r ≤ gronwallBound r A B (b - a) := by
      simpa only [gronwallBound_x0] using gronwallBound_mono hr hB hA (sub_nonneg.mpr hab)
    linarith
  obtain ⟨K, hK, hK_fderiv⟩ := exists_norm_fderiv_cutoffPFODEField_le pData R (b := b) ha
  have hF_cont := continuousOn_cutoffPFODEField pData R (b := b) ha
  have hF_smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (cutoffPFODEField pData R t) :=
    fun t ht ↦ contDiff_cutoffPFODEField pData R (ha.trans_le ht.1)
  have hF_lip : ∀ t ∈ Icc a b, ∀ x y,
      ‖cutoffPFODEField pData R t x - cutoffPFODEField pData R t y‖ ≤ K * ‖x - y‖ :=
    fun t ht x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hF_smooth t ht).differentiable (by simp) w)
      (fun w _ ↦ hK_fderiv t ht w) (mem_univ y) (mem_univ x)
  refine ⟨R, K, hR_ge, hK, hF_cont, hF_smooth,
    fun k ↦ continuousOn_iteratedFDeriv_cutoffPFODEField pData R ha k, hK_fderiv, hF_lip, ?_⟩
  intro t₀ ht₀ t ht z₀ hz₀
  have hz₀_norm : ‖z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀
  let φ := ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z₀
  have hφ_cont : ContinuousOn φ (Icc a b) := ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip z₀
  have hφ_lt : ∀ s ∈ Icc a b, ‖φ s‖ < R := norm_lt_gronwall_of_deriv hr hA hB Subset.rfl ht₀
    (fun s hs x ↦ (norm_cutoffPFODEField_le pData R s x).trans
      (hgrowth s (Ioo_subset_Icc_self hs) x))
    hφ_cont (by simpa [φ, ODE.nonautFlow_init _ ht₀] using hz₀_norm)
    (fun s hs ↦ ODE.hasDerivAt_nonautFlow ht₀ hF_cont hF_lip z₀ hs)
  refine ⟨hφ_lt t ht, ?_⟩
  let J := Icc (min t₀ t) (max t₀ t)
  have hJ0 : t₀ ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hJ1 : t ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub : J ⊆ Icc a b :=
    fun s hs ↦ ⟨(le_min ht₀.1 ht.1).trans hs.1, hs.2.trans (max_le ht₀.2 ht.2)⟩
  have hex : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ J ∧
      ∀ s ∈ J, γ s = z₀ + ∫ τ in t₀..s, rescaledPFODEField pData τ (γ τ) := by
    refine ⟨φ, hφ_cont.mono hsub, fun s hs ↦ ?_⟩
    rw [show φ s = z₀ + ∫ τ in t₀..s, cutoffPFODEField pData R τ (φ τ) from
      ODE.nonautFlow_eq_integral ht₀ hF_cont hF_lip z₀ (hsub hs)]
    exact congrArg (z₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦
      cutoffPFODEField_eq_of_norm_le pData τ (hφ_lt τ (hsub (uIcc_subset_Icc hJ0 hs hτ))).le)
  rw [rescaledPFFlow_def, ODE.nonautFlowGlobal_def, ODE.nonautFlow_def, dite_eq_left hex]
  let γ := Classical.choose hex; obtain ⟨hγ_cont, hγ_eq⟩ := Classical.choose_spec hex
  have hγ_init : γ t₀ = z₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ_eq t₀ hJ0
  have ha' := lt_min (ha.trans_le ht₀.1) (ha.trans_le ht.1)
  have hres_cont : ContinuousOn (Function.uncurry (rescaledPFODEField pData)) (J ×ˢ univ) := by
    rw [show Function.uncurry (rescaledPFODEField pData) = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        -Real.exp (2 * p.1) • rescaledScore pData p.1 p.2 from
      by ext ⟨τ, z⟩; simp [rescaledPFODEField_apply]]
    exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).neg).contDiffOn.smul
      (contDiffOn_rescaledScore pData)).continuousOn.mono fun _ hp ↦ ha'.trans_le hp.1.1
  have hγ_deriv := hasDerivAt_of_integral_eq hJ0 hres_cont hγ_cont hγ_eq
  have hγ_lt := norm_lt_gronwall_of_deriv hr hA hB hsub hJ0
    (fun s hs x ↦ hgrowth s (hsub (Ioo_subset_Icc_self hs)) x)
    hγ_cont (by simpa [γ, hγ_init] using hz₀_norm) hγ_deriv
  have hγ_cut : ∀ s ∈ Ioo (min t₀ t) (max t₀ t),
      HasDerivAt γ (cutoffPFODEField pData R s (γ s)) s := fun s hs ↦ by
    rw [cutoffPFODEField_eq_of_norm_le pData s (hγ_lt s (Ioo_subset_Icc_self hs)).le]
    exact hγ_deriv s hs
  have heq_sub := ODE.eq_nonautFlow_of_hasDerivAt hJ0 (hF_cont.mono (prod_mono_left hsub))
    (fun τ hτ ↦ hF_lip τ (hsub hτ)) hγ_cont hγ_init hγ_cut hJ1
  exact (heq_sub.trans (ODE.nonautFlowGlobal_eq_nonautFlow hJ0 hJ1
    (hF_cont.mono (prod_mono_left hsub)) (fun τ hτ ↦ hF_lip τ (hsub hτ)) z₀).symm).trans
    (ODE.nonautFlowGlobal_eq_nonautFlow ht₀ ht hF_cont hF_lip z₀)

/-- Uniqueness of solutions to the rescaled Probability Flow ODE on `[a, b] ⊂ (0, ∞)`. -/
theorem eq_rescaledPFFlow_of_hasDerivAt {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {a b t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ ∈ Icc a b)
    {z₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ t₀ = z₀)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (rescaledPFODEField pData t (γ t)) t) :
    ∀ t ∈ Icc a b, γ t = rescaledPFFlow pData t₀ t z₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont.norm
  let r : ℝ := max ‖z₀‖ (max M 0)
  obtain ⟨R, _, hR_ge, _, hF_cont, _, _, _, hF_lip, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData ha (ht₀.1.trans ht₀.2)
      (le_trans (norm_nonneg z₀) (le_max_left _ _))
  have hz₀ : z₀ ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left ‖z₀‖ (max M 0)
  have hγ_cut : ∀ t ∈ Ioo a b, HasDerivAt γ (cutoffPFODEField pData R t (γ t)) t :=
    fun t ht ↦ by
      have hnt : ‖γ t‖ ≤ R := (Real.le_norm_self _).trans ((hM t (Ioo_subset_Icc_self ht)).trans
        ((le_max_left M 0).trans ((le_max_right ‖z₀‖ _).trans (by linarith))))
      rw [cutoffPFODEField_eq_of_norm_le pData t hnt]; exact hγ_deriv t ht
  exact fun t ht ↦
    (ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip hγ_cont hγ_init hγ_cut ht).trans
      (hflow t₀ ht₀ t ht z₀ hz₀).2.symm

/-! ### Section 3: Public Flow Laws for `rescaledPFFlow` and `pfFlow` -/

theorem rescaledPFFlow_eq_integral {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₀ t₁ z₀ =
      z₀ + ∫ s in t₀..t₁, rescaledPFODEField pData s (rescaledPFFlow pData t₀ s z₀) := by
  obtain ⟨R, _, _, _, hF_cont, _, _, _, hF_lip, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData (lt_min ht₀ ht₁) min_le_max (norm_nonneg z₀)
  have h0 : t₀ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_left _ _, le_max_left _ _⟩
  have h1 : t₁ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hz₀ : z₀ ∈ Metric.closedBall 0 ‖z₀‖ := by simp [Metric.mem_closedBall, dist_zero_right]
  rw [(hflow t₀ h0 t₁ h1 z₀ hz₀).2, ODE.nonautFlow_eq_integral h0 hF_cont hF_lip z₀ h1]
  refine congrArg (z₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  obtain ⟨hs_lt, hs_eq⟩ := hflow t₀ h0 s (uIcc_subset_Icc h0 h1 hs) z₀ hz₀
  rw [hs_eq, cutoffPFODEField_eq_of_norm_le pData s hs_lt.le]

private lemma rescaledPFFlow_cutoff_window {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ R K : ℝ, let a := min t₀ t₁ / 2; let b := max t₀ t₁ + 1
      t₀ ∈ Icc a b ∧ t₁ ∈ Ioo a b ∧
      ContinuousOn (Function.uncurry (cutoffPFODEField pData R)) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ x y,
        ‖cutoffPFODEField pData R t x - cutoffPFODEField pData R t y‖ ≤ K * ‖x - y‖) ∧
      ‖ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z₀ t₁‖ < R ∧
      (fun t ↦ rescaledPFFlow pData t₀ t z₀) =ᶠ[𝓝 t₁]
        ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z₀ := by
  let a := min t₀ t₁ / 2; let b := max t₀ t₁ + 1; have hm : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith [min_le_max (a := t₀) (b := t₁)]
  obtain ⟨R, K, _, _, hF_cont, _, _, _, hF_lip, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData ha hab (norm_nonneg z₀)
  have h0 : t₀ ∈ Icc a b := by
    dsimp only [a, b]; exact ⟨by linarith [min_le_left t₀ t₁], by linarith [le_max_left t₀ t₁]⟩
  have h1 : t₁ ∈ Ioo a b := by
    dsimp only [a, b]; exact ⟨by linarith [min_le_right t₀ t₁], by linarith [le_max_right t₀ t₁]⟩
  have hz₀ : z₀ ∈ Metric.closedBall 0 ‖z₀‖ := by simp [Metric.mem_closedBall, dist_zero_right]
  refine ⟨R, K, h0, h1, hF_cont, hF_lip, (hflow t₀ h0 t₁ (Ioo_subset_Icc_self h1) z₀ hz₀).1, ?_⟩
  filter_upwards [Icc_mem_nhds h1.1 h1.2] with s hs; exact (hflow t₀ h0 s hs z₀ hz₀).2

theorem continuousOn_rescaledPFFlow_time {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ : ℝ} (ht₀ : 0 < t₀) (z₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ rescaledPFFlow pData t₀ t z₀) (Ioi 0) := fun t₁ ht₁ ↦ by
  obtain ⟨_, _, h0, h1, hF_cont, hF_lip, _, hev⟩ := rescaledPFFlow_cutoff_window pData ht₀ ht₁ z₀
  exact ((ODE.continuousOn_nonautFlow h0 hF_cont hF_lip z₀).continuousAt
    (Icc_mem_nhds h1.1 h1.2) |>.congr hev.symm).continuousWithinAt

theorem hasDerivAt_rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ rescaledPFFlow pData t₀ s z₀)
      (rescaledPFODEField pData t (rescaledPFFlow pData t₀ t z₀)) t := by
  obtain ⟨_, _, h0, h1, hF_cont, hF_lip, ht_lt, hev⟩ := rescaledPFFlow_cutoff_window pData ht₀ ht z₀
  have hd := ODE.hasDerivAt_nonautFlow h0 hF_cont hF_lip z₀ h1
  rw [cutoffPFODEField_eq_of_norm_le pData t ht_lt.le, ← hev.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq hev

theorem contDiff_rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    ContDiff ℝ ∞ (rescaledPFFlow pData t₀ t₁) := by
  rw [contDiff_iff_contDiffAt]; intro z₀
  obtain ⟨R, _, _, _, _, hF_smooth, hF_iter, hF_deriv_le, _, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData (lt_min ht₀ ht₁) min_le_max (by positivity : 0 ≤ ‖z₀‖ + 1)
  have h0 : t₀ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_left _ _, le_max_left _ _⟩
  have h1 : t₁ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_right _ _, le_max_right _ _⟩
  refine (ODE.contDiff_infty_nonautFlow h0 h1 hF_smooth hF_iter hF_deriv_le).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
  have hdz : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
  exact (hflow t₀ h0 t₁ h1 z (by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_norm_le z z₀])).2

theorem differentiable_rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Differentiable ℝ (rescaledPFFlow pData t₀ t₁) :=
  (contDiff_rescaledPFFlow pData ht₀ ht₁).differentiable (by simp)

theorem rescaledPFFlow_comp {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ t₂ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₁ t₂ (rescaledPFFlow pData t₀ t₁ z₀) =
      rescaledPFFlow pData t₀ t₂ z₀ := by
  let a := min t₀ (min t₁ t₂); let b := max t₀ (max t₁ t₂)
  let z₁ := rescaledPFFlow pData t₀ t₁ z₀
  obtain ⟨R, _, _, _, hF_cont, _, _, _, hF_lip, hflow⟩ := rescaledPFFlow_eq_cutoffFlow pData
    (lt_min ht₀ (lt_min ht₁ ht₂)) (le_trans (min_le_left _ _) (le_max_left _ _))
    (le_trans (norm_nonneg z₀) (le_max_left _ _))
  have h0 : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have h1 : t₁ ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have h2 : t₂ ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hz₀ : z₀ ∈ Metric.closedBall 0 (max ‖z₀‖ ‖z₁‖) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _
  have hz₁ : z₁ ∈ Metric.closedBall 0 (max ‖z₀‖ ‖z₁‖) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _
  rw [(hflow t₁ h1 t₂ h2 z₁ hz₁).2]
  change ODE.nonautFlow (cutoffPFODEField pData R) a b t₁ (rescaledPFFlow pData t₀ t₁ z₀) t₂ = _
  rw [(hflow t₀ h0 t₁ h1 z₀ hz₀).2, (hflow t₀ h0 t₂ h2 z₀ hz₀).2]
  exact ODE.nonautFlow_comp h0 h1 h2 hF_cont hF_lip z₀

theorem rescaledPFFlow_inv {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₁ t₀ (rescaledPFFlow pData t₀ t₁ z₀) = z₀ := by
  rw [rescaledPFFlow_comp pData ht₀ ht₁ ht₀ z₀, rescaledPFFlow_self]

theorem rescaledPFFlow_inj {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Function.Injective (rescaledPFFlow pData t₀ t₁) :=
  Function.LeftInverse.injective (g := rescaledPFFlow pData t₁ t₀)
    (rescaledPFFlow_inv pData ht₀ ht₁)

theorem rescaledPFFlow_bijective {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Function.Bijective (rescaledPFFlow pData t₀ t₁) :=
  ⟨rescaledPFFlow_inj pData ht₀ ht₁,
    Function.RightInverse.surjective (g := rescaledPFFlow pData t₁ t₀)
      (rescaledPFFlow_inv pData ht₁ ht₀)⟩

theorem measurable_rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Measurable (rescaledPFFlow pData t₀ t₁) :=
  (contDiff_rescaledPFFlow pData ht₀ ht₁).continuous.measurable

private lemma exp_smul_neg {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp t • (Real.exp (-t) • x) = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private lemma exp_neg_smul_rescaledPFODEField_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    (-Real.exp (-t)) • z + Real.exp (-t) • rescaledPFODEField pData t z =
      pfODEField pData t (Real.exp (-t) • z) := by
  rw [rescaledPFODEField_apply, pfODEField_apply, score_eq_exp_smul_rescaledScore pData ht,
    exp_smul_neg t z]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show -Real.exp (-t) * z i + Real.exp (-t) * (-Real.exp (2 * t) * rescaledScore pData t z i) =
      -(Real.exp (-t) * z i) - (Real.exp (-t) * Real.exp (2 * t)) * rescaledScore pData t z i by
      ring, ← Real.exp_add, show -t + 2 * t = t by ring]

/-- Exponential coordinate conjugation `Φ_{t₀ → t₁}(x₀) = e^{-t₁} Ψ_{t₀ → t₁}(e^{t₀} x₀)`
between the forward OU Probability Flow ODE and the rescaled Probability Flow ODE. -/
theorem pfFlow_eq_exp_neg_smul_rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pfFlow pData t₀ t₁ x₀ = Real.exp (-t₁) • rescaledPFFlow pData t₀ t₁ (Real.exp t₀ • x₀) := by
  let a := min t₀ t₁; let b := max t₀ t₁; have ha := lt_min ht₀ ht₁
  have h0 : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have h1 : t₁ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  let z₀ := Real.exp t₀ • x₀
  let xcurve : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ Real.exp (-s) • rescaledPFFlow pData t₀ s z₀
  have hx_deriv : ∀ s ∈ Icc a b, HasDerivAt xcurve (pfODEField pData s (xcurve s)) s :=
    fun s hs ↦ by
      have hs_pos := ha.trans_le hs.1
      refine (((hasDerivAt_id s).neg.exp).smul
        (hasDerivAt_rescaledPFFlow pData ht₀ hs_pos z₀)).congr_deriv ?_
      simpa [add_comm] using exp_neg_smul_rescaledPFODEField_eq pData hs_pos _
  have hx_cont : ContinuousOn xcurve (Icc a b) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.smul
      ((continuousOn_rescaledPFFlow_time pData ht₀ z₀).mono fun _ hs ↦ ha.trans_le hs.1)
  have hpf_cont : ContinuousOn (Function.uncurry (pfODEField pData)) (Icc a b ×ˢ univ) := by
    rw [show Function.uncurry (pfODEField pData) = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        -p.2 - score pData p.1 p.2 from by ext ⟨τ, x⟩; simp [pfODEField_apply]]
    exact (continuousOn_snd.neg.sub (contDiffOn_score pData).continuousOn).mono
      fun _ hp ↦ ha.trans_le hp.1.1
  have hex : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ (Icc a b) ∧
      ∀ s ∈ Icc a b, γ s = x₀ + ∫ τ in t₀..s, pfODEField pData τ (γ τ) := by
    refine ⟨xcurve, hx_cont, fun s hs ↦ ?_⟩
    have hint : IntervalIntegrable (fun τ ↦ pfODEField pData τ (xcurve τ)) volume t₀ s :=
      ((hpf_cont.comp (continuousOn_id.prodMk hx_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono
        (uIcc_subset_Icc h0 hs)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hx_deriv τ (uIcc_subset_Icc h0 hs hτ)) hint,
      show xcurve t₀ = x₀ by simp [xcurve, z₀, smul_smul, ← Real.exp_add], add_sub_cancel]
  rw [pfFlow_def, ODE.nonautFlowGlobal_def, ODE.nonautFlow_def, dite_eq_left hex]
  let γ := Classical.choose hex; obtain ⟨hγ_cont, hγ_eq⟩ := Classical.choose_spec hex
  have hγ_init : γ t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ_eq t₀ h0
  have hγ_deriv := hasDerivAt_of_integral_eq h0 hpf_cont hγ_cont hγ_eq
  let η : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.exp s • γ s
  have hη_cont : ContinuousOn η (Icc a b) := Real.continuous_exp.continuousOn.smul hγ_cont
  have hη_init : η t₀ = z₀ := by simp [η, z₀, hγ_init]
  have hη_deriv : ∀ s ∈ Ioo a b, HasDerivAt η (rescaledPFODEField pData s (η s)) s := fun s hs ↦ by
    have hs_pos := ha.trans_le (Ioo_subset_Icc_self hs).1
    refine ((Real.hasDerivAt_exp s).smul (hγ_deriv s hs)).congr_deriv ?_
    have hconj := exp_neg_smul_rescaledPFODEField_eq pData hs_pos (η s)
    have hneg : Real.exp (-s) • η s = γ s := by simp [η, smul_smul, ← Real.exp_add]
    rw [hneg, neg_smul, hneg] at hconj
    have hs1 := congrArg (Real.exp s • ·) hconj
    rw [smul_add, smul_neg, exp_smul_neg] at hs1; rw [← hs1]; abel
  have hη_eq := eq_rescaledPFFlow_of_hasDerivAt pData ha h0 hη_cont hη_init hη_deriv t₁ h1
  calc γ t₁ = Real.exp (-t₁) • (Real.exp t₁ • γ t₁) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t₁) • rescaledPFFlow pData t₀ t₁ (Real.exp t₀ • x₀) := by rw [← hη_eq]

theorem rescaledPFFlow_eq_exp_smul_pfFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₀ t₁ z₀ = Real.exp t₁ • pfFlow pData t₀ t₁ (Real.exp (-t₀) • z₀) := by
  rw [pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht₁ (Real.exp (-t₀) • z₀),
    exp_smul_neg t₀ z₀, exp_smul_neg t₁]

theorem contDiff_pfFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    ContDiff ℝ ∞ (pfFlow pData t₀ t₁) := by
  rw [show pfFlow pData t₀ t₁ =
      fun x ↦ Real.exp (-t₁) • rescaledPFFlow pData t₀ t₁ (Real.exp t₀ • x) from
    funext (pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht₁)]
  exact (contDiff_const (c := Real.exp (-t₁))).smul
    ((contDiff_rescaledPFFlow pData ht₀ ht₁).comp
      ((contDiff_const (c := Real.exp t₀)).smul contDiff_id))

theorem hasDerivAt_pfFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ pfFlow pData t₀ s x₀) (pfODEField pData t (pfFlow pData t₀ t x₀)) t := by
  have hd : HasDerivAt (fun s ↦ Real.exp (-s) • rescaledPFFlow pData t₀ s (Real.exp t₀ • x₀))
      (pfODEField pData t (pfFlow pData t₀ t x₀)) t := by
    refine (((hasDerivAt_id t).neg.exp).smul
      (hasDerivAt_rescaledPFFlow pData ht₀ ht (Real.exp t₀ • x₀))).congr_deriv ?_
    rw [pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht x₀]
    simpa [add_comm] using exp_neg_smul_rescaledPFODEField_eq pData ht _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ hs x₀

theorem pfFlow_comp {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ t₂ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pfFlow pData t₁ t₂ (pfFlow pData t₀ t₁ x₀) = pfFlow pData t₀ t₂ x₀ := by
  rw [pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₁ ht₂,
    pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht₁,
    pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht₂, exp_smul_neg,
    rescaledPFFlow_comp pData ht₀ ht₁ ht₂]

theorem pfFlow_inv {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pfFlow pData t₁ t₀ (pfFlow pData t₀ t₁ x₀) = x₀ := by
  rw [pfFlow_comp pData ht₀ ht₁ ht₀ x₀, pfFlow_self]

theorem measurable_pfFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Measurable (pfFlow pData t₀ t₁) :=
  (contDiff_pfFlow pData ht₀ ht₁).continuous.measurable

private lemma validGrid_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {j : ℕ} (hj : j ≤ K + 1) : 0 < t j := by
  induction j with
  | zero => rw [hg.t_zero]; exact hg.delta_pos
  | succ m ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (hg.strict_mono m (Nat.le_of_succ_le_succ hj))

theorem measurable_trueMidpoint {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Measurable (trueMidpoint pData t k) := by
  rw [show trueMidpoint pData t k = pfFlow pData (t k) (t (k - 2)) from
    funext (trueMidpoint_def pData t k)]
  exact measurable_pfFlow pData (validGrid_pos hg hkK) (validGrid_pos hg (by omega))

end Papers.arxiv_2508_16306
