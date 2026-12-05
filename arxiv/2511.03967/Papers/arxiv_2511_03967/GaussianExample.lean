module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen
public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2511_03967.ConditionalSurvival
import Papers.arxiv_2511_03967.DelayAnalysis
import Papers.arxiv_2511_03967.FalseAlarm
import Papers.arxiv_2511_03967.FalseIsolation

/-!
# Multi-Stream Gaussian Non-Vacuity Witness for Theorems 1–3 and Unified Calibration

This module constructs an explicit two-stream (`Fin 2`, `Nontrivial (Fin 2)`) Gaussian
change-point family on `EuclideanSpace ℝ (Fin 1)` with pre-change densities `𝓝(0, 1)`, distinct
post-change mean-shifted densities `𝓝(1, 1)` and `𝓝(2, 1)`, and explicit unit multipliers
`λ k = 1`, verifies **all** hypotheses of Theorems 1–3 and `tendsto_lordenDelay_log_div` jointly
(including `IsChangePointFamily`, `HasHyvarinenRegularity`, positive Fisher divergences, exact unit
exponential moments `E_∞[exp(Y_k)] = 1`, bounded conditional overshoot `ω_k ≤ 2` via Mills' ratio,
and post-change `L²` integrability of `U_k^+`), and instantiates both
`exists_alpha_minScusum_mem_diagnosisClass` and `tendsto_lordenDelay_log_div` on this model.

## Main declarations

- `Papers.arxiv_2511_03967.multiGaussianMean`,
  `Papers.arxiv_2511_03967.multiGaussianPre`,
  `Papers.arxiv_2511_03967.multiGaussianPost`,
  `Papers.arxiv_2511_03967.multiGaussianLam`: explicit two-stream shifted Gaussian model.
- `Papers.arxiv_2511_03967.isChangePointFamily_multiGaussian`,
  `Papers.arxiv_2511_03967.integral_exp_channelIncrement_multiGaussian_eq_one`,
  `Papers.arxiv_2511_03967.bddAbove_overshoot_multiGaussian`,
  `Papers.arxiv_2511_03967.integrable_posPart_sq_scoreDiff_multiGaussian`: joint verification of
  every standing hypothesis on `Fin 2`.
- `Papers.arxiv_2511_03967.exists_alpha_minScusum_mem_diagnosisClass_multiGaussian`,
  `Papers.arxiv_2511_03967.tendsto_lordenDelay_log_div_multiGaussian`: non-vacuous joint
  instantiations of unified threshold calibration and asymptotic delay optimality.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section MultiStreamGaussianModel

/-- Two-stream post-change means `(1, 2)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def multiGaussianMean (k : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (fun _ ↦ (k : ℝ) + 1)

/-- Definitional formula for `multiGaussianMean`. -/
theorem multiGaussianMean_def (k : Fin 2) :
    multiGaussianMean k = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (fun _ ↦ (k : ℝ) + 1) := by rfl

/-- Coordinate evaluation of `multiGaussianMean`. -/
@[simp] theorem multiGaussianMean_coord (k : Fin 2) :
    multiGaussianMean k 0 = (k : ℝ) + 1 := by rfl

/-- Pre-change standard normal density `𝓝(0, 1)` on each stream `k : Fin 2`. -/
noncomputable def multiGaussianPre (_ : Fin 2) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  InformationTheory.isotropicGaussianDensity 0 1

/-- Definitional formula for `multiGaussianPre`. -/
theorem multiGaussianPre_def (k : Fin 2) :
    multiGaussianPre k = InformationTheory.isotropicGaussianDensity 0 1 := by rfl

/-- Post-change shifted Gaussian density `𝓝(k + 1, 1)` on stream `k : Fin 2`. -/
noncomputable def multiGaussianPost (k : Fin 2) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  InformationTheory.isotropicGaussianDensity (multiGaussianMean k) 1

/-- Definitional formula for `multiGaussianPost`. -/
theorem multiGaussianPost_def (k : Fin 2) :
    multiGaussianPost k = InformationTheory.isotropicGaussianDensity (multiGaussianMean k) 1 := by
  rfl

/-- Explicit unit SCUSUM multipliers `λ k = 1` for the equal-variance shifted Gaussian streams. -/
def multiGaussianLam (_ : Fin 2) : ℝ := 1

/-- Definitional formula for `multiGaussianLam`. -/
theorem multiGaussianLam_def (k : Fin 2) : multiGaussianLam k = 1 := by rfl

private lemma measurable_multiGaussianPre (k : Fin 2) : Measurable (multiGaussianPre k) :=
  (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0 (n := 0)).continuous.measurable

private lemma measurable_multiGaussianPost (k : Fin 2) : Measurable (multiGaussianPost k) :=
  (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one (multiGaussianMean k)
    (n := 0)).continuous.measurable

private lemma multiGaussianPre_nonneg (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ multiGaussianPre k x :=
  InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x

private lemma multiGaussianPost_nonneg (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ multiGaussianPost k x :=
  InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one (multiGaussianMean k) x

private lemma norm_sub_sq_euclid1 (x μ : EuclideanSpace ℝ (Fin 1)) :
    ‖x - μ‖ ^ 2 = (x 0 - μ 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma isotropicGaussianDensity_unit_euclid1 (μ x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity μ 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0 - μ 0) ^ 2 / 2) := by
  rw [InformationTheory.isotropicGaussianDensity_def, norm_sub_sq_euclid1, Nat.cast_one,
    zpow_neg_one]; ring_nf

private noncomputable def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1Equiv :
    MeasurePreserving euclid1Equiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma euclid1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : euclid1Equiv x = x 0 := rfl

/-- The two-stream Gaussian model satisfies `IsChangePointFamily` on `canonicalObs`,
`canonicalPreChangeMeasure`, and `canonicalChangePointMeasure`. -/
theorem isChangePointFamily_multiGaussian :
    IsChangePointFamily multiGaussianPre multiGaussianPost canonicalObs
      (canonicalPreChangeMeasure multiGaussianPre)
      (canonicalChangePointMeasure multiGaussianPre multiGaussianPost) :=
  isChangePointFamily_canonical measurable_multiGaussianPre multiGaussianPre_nonneg
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0)
    measurable_multiGaussianPost multiGaussianPost_nonneg
    (fun k ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one (multiGaussianMean k))

/-- Hyvärinen regularity holds for `(multiGaussianPre k, multiGaussianPre k)`. -/
theorem hasHyvarinenRegularity_multiGaussian_ff (k : Fin 2) :
    InformationTheory.HasHyvarinenRegularity (multiGaussianPre k) (multiGaussianPre k) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one 0 0

/-- Hyvärinen regularity holds for `(multiGaussianPre k, multiGaussianPost k)`. -/
theorem hasHyvarinenRegularity_multiGaussian_fg (k : Fin 2) :
    InformationTheory.HasHyvarinenRegularity (multiGaussianPre k) (multiGaussianPost k) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one
    0 (multiGaussianMean k)

/-- Hyvärinen regularity holds for `(multiGaussianPost k, multiGaussianPre k)`. -/
theorem hasHyvarinenRegularity_multiGaussian_gf (k : Fin 2) :
    InformationTheory.HasHyvarinenRegularity (multiGaussianPost k) (multiGaussianPre k) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one
    (multiGaussianMean k) 0

/-- Hyvärinen regularity holds for `(multiGaussianPost k, multiGaussianPost k)`. -/
theorem hasHyvarinenRegularity_multiGaussian_gg (k : Fin 2) :
    InformationTheory.HasHyvarinenRegularity (multiGaussianPost k) (multiGaussianPost k) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one
    (multiGaussianMean k) (multiGaussianMean k)

/-- Strict positivity of pre-to-post Fisher divergence on each stream `k : Fin 2`. -/
theorem fisherDivergence_multiGaussian_fg_pos (k : Fin 2) :
    0 < InformationTheory.fisherDivergence (multiGaussianPre k) (multiGaussianPost k) := by
  rw [multiGaussianPre_def, multiGaussianPost_def,
    InformationTheory.fisherDivergence_isotropicGaussianDensity_same_scale zero_lt_one,
    norm_sub_sq_euclid1, multiGaussianMean_coord]
  simp only [PiLp.zero_apply, zero_sub, neg_sq]
  positivity

/-- Strict positivity of post-to-pre Fisher divergence on each stream `k : Fin 2`. -/
theorem fisherDivergence_multiGaussian_gf_pos (k : Fin 2) :
    0 < InformationTheory.fisherDivergence (multiGaussianPost k) (multiGaussianPre k) := by
  rw [multiGaussianPre_def, multiGaussianPost_def,
    InformationTheory.fisherDivergence_isotropicGaussianDensity_same_scale zero_lt_one,
    norm_sub_sq_euclid1, multiGaussianMean_coord]
  simp only [PiLp.zero_apply, sub_zero]
  positivity

/-- Closed-form affine Hyvärinen score difference
`U_k(x) = ((k : ℝ) + 1) * x 0 - ((k : ℝ) + 1) ^ 2 / 2`. -/
theorem scoreDiff_multiGaussian (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff multiGaussianPre multiGaussianPost k x =
      ((k : ℝ) + 1) * x 0 - ((k : ℝ) + 1) ^ 2 / 2 := by
  rw [scoreDiff_apply, multiGaussianPre_def, multiGaussianPost_def,
    InformationTheory.hyvarinenScore_isotropicGaussianDensity zero_lt_one 0 x,
    InformationTheory.hyvarinenScore_isotropicGaussianDensity zero_lt_one (multiGaussianMean k) x,
    norm_sub_sq_euclid1, norm_sub_sq_euclid1, multiGaussianMean_coord]
  simp only [PiLp.zero_apply, sub_zero]; ring

/-- Exponential-moment identity `E_∞[exp(Y_k(X_{k, 0}))] = 1` at `λ k = 1` on every stream. -/
theorem integral_exp_channelIncrement_multiGaussian_eq_one (k : Fin 2) :
    ∫ ω, Real.exp (channelIncrement multiGaussianPre multiGaussianPost multiGaussianLam
      canonicalObs k 0 ω) ∂(canonicalPreChangeMeasure multiGaussianPre) = 1 := by
  let hM := isChangePointFamily_multiGaussian
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.exp (multiGaussianLam k * scoreDiff multiGaussianPre multiGaussianPost k x) *
        multiGaussianPre k x = multiGaussianPost k x := fun x ↦ by
    rw [multiGaussianLam_def, one_mul, scoreDiff_multiGaussian, multiGaussianPre_def,
      multiGaussianPost_def, isotropicGaussianDensity_unit_euclid1,
      isotropicGaussianDensity_unit_euclid1]
    simp only [PiLp.zero_apply, sub_zero, multiGaussianMean_coord]
    rw [← mul_assoc, mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (multiGaussianLam k * scoreDiff multiGaussianPre multiGaussianPost k x)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_scoreDiff multiGaussianPre multiGaussianPost k))
  simp_rw [channelIncrement_apply, scusumIncrement_apply]
  rw [← integral_map (hM.measurable_obs k 0).aemeasurable hmeas.aestronglyMeasurable,
    hM.map_inf k 0, integral_densityMeasure (measurable_multiGaussianPre k)
      (multiGaussianPre_nonneg k)]
  simp_rw [hpt]
  exact InformationTheory.integral_isotropicGaussianDensity zero_lt_one (multiGaussianMean k)

/-- Post-change `L²` integrability of `U_k^+` on every stream `k : Fin 2`. -/
theorem integrable_posPart_sq_scoreDiff_multiGaussian (k : Fin 2) :
    Integrable (fun ω ↦
        (max (scoreDiff multiGaussianPre multiGaussianPost k (canonicalObs k 0 ω)) 0) ^ 2)
      (postChangeMeasure (canonicalChangePointMeasure multiGaussianPre multiGaussianPost) k) := by
  let hM := isChangePointFamily_multiGaussian
  let c : ℝ := (k : ℝ) + 1
  have hmeas_sq : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2 *
        multiGaussianPost k x) :=
    (((measurable_scoreDiff multiGaussianPre multiGaussianPost k).max
      measurable_const).pow_const 2).mul (measurable_multiGaussianPost k)
  have hdom1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0 - c) ^ 2 * multiGaussianPost k x) := by
    let e := euclid1Equiv
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - c) ^ 2 * multiGaussianPost k x) =
        (fun t : ℝ ↦ (t - c) ^ 2 * gaussianPDFReal c 1 t) ∘ euclid1Equiv := by
      ext x
      rw [Function.comp_apply, euclid1Equiv_apply, multiGaussianPost_def,
        isotropicGaussianDensity_unit_euclid1, multiGaussianMean_coord, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one]; dsimp [c]
    rw [heq, measurePreserving_euclid1Equiv.integrable_comp_emb e.measurableEmbedding]
    have hvar : Integrable (fun t : ℝ ↦ (t - c) ^ 2) (gaussianReal c 1) :=
      (memLp_id_gaussianReal 2).sub (memLp_const c) |>.integrable_sq
    rw [gaussianReal_of_var_ne_zero c one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hvar
    simpa [toReal_gaussianPDF] using hvar
  have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 * c ^ 2) * ((x 0 - c) ^ 2 * multiGaussianPost k x) +
        (c ^ 4 / 2) * multiGaussianPost k x) :=
    (hdom1.const_mul (2 * c ^ 2)).add
      ((InformationTheory.integrable_isotropicGaussianDensity zero_lt_one
        (multiGaussianMean k)).const_mul (c ^ 4 / 2))
  have hdens : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2)
      (densityMeasure (multiGaussianPost k)) := by
    rw [integrable_densityMeasure_iff (measurable_multiGaussianPost k) (multiGaussianPost_nonneg k)]
    refine hdom2.mono' hmeas_sq.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (multiGaussianPost_nonneg k x))]
    have hscore : scoreDiff multiGaussianPre multiGaussianPost k x = c * (x 0 - c) + c ^ 2 / 2 := by
      rw [scoreDiff_multiGaussian]; dsimp only [c]; ring
    have hmax_abs : (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2 ≤
        (scoreDiff multiGaussianPre multiGaussianPost k x) ^ 2 := by
      rcases le_or_gt (scoreDiff multiGaussianPre multiGaussianPost k x) 0 with hle | hgt
      · rw [max_eq_right hle]
        simpa using sq_nonneg (scoreDiff multiGaussianPre multiGaussianPost k x)
      · rw [max_eq_left hgt.le]
    have hquad : (c * (x 0 - c) + c ^ 2 / 2) ^ 2 ≤
        2 * (c * (x 0 - c)) ^ 2 + 2 * (c ^ 2 / 2) ^ 2 := by
      nlinarith [sq_nonneg (c * (x 0 - c) - c ^ 2 / 2)]
    have hbound : (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2 ≤
        2 * c ^ 2 * (x 0 - c) ^ 2 + c ^ 4 / 2 := by
      calc (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2
          ≤ (scoreDiff multiGaussianPre multiGaussianPost k x) ^ 2 := hmax_abs
        _ = (c * (x 0 - c) + c ^ 2 / 2) ^ 2 := by rw [hscore]
        _ ≤ 2 * (c * (x 0 - c)) ^ 2 + 2 * (c ^ 2 / 2) ^ 2 := hquad
        _ = 2 * c ^ 2 * (x 0 - c) ^ 2 + c ^ 4 / 2 := by ring
    calc _ ≤ (2 * c ^ 2 * (x 0 - c) ^ 2 + c ^ 4 / 2) * multiGaussianPost k x :=
          mul_le_mul_of_nonneg_right hbound (multiGaussianPost_nonneg k x)
      _ = _ := by rw [multiGaussianPost_def]; ring
  have hmap : Integrable (fun x ↦ (max (scoreDiff multiGaussianPre multiGaussianPost k x) 0) ^ 2)
      ((postChangeMeasure (canonicalChangePointMeasure multiGaussianPre multiGaussianPost) k).map
        (canonicalObs k 0)) := (hM.map_postChange_self k 0).symm ▸ hdens
  exact (integrable_map_measure hmap.aestronglyMeasurable
    (hM.measurable_obs k 0).aemeasurable).mp hmap

section MillsOvershoot

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) volume := by
  have hg := integrable_gaussianPDFReal 0 1
  have heq : (fun z : ℝ ↦ Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 z) =
      fun z ↦ Real.exp (-z ^ 2 / 2) := by
    ext z; rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne']
  rw [← heq]; exact hg.const_mul _

private lemma integrable_mul_exp_neg_sq_div_two :
    Integrable (fun z : ℝ ↦ z * Real.exp (-z ^ 2 / 2)) volume := by
  have hg := (integrable_gaussianPDFReal 0 2).const_mul (Real.sqrt (2 * Real.pi * 2))
  have hdom_eq : (fun z : ℝ ↦ Real.sqrt (2 * Real.pi * 2) * gaussianPDFReal 0 2 z) =
      fun z ↦ Real.exp (-z ^ 2 / 4) := by
    ext z; rw [gaussianPDFReal_def]
    simp only [NNReal.coe_ofNat, sub_zero]
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne']
    ring_nf
  rw [hdom_eq] at hg
  refine hg.mono' (continuous_id.mul (Real.continuous_exp.comp
    ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : |z| ≤ 1 + z ^ 2 / 4 := by
    nlinarith [sq_abs z, sq_nonneg (|z| - 2)]
  have h2 : 1 + z ^ 2 / 4 ≤ Real.exp (z ^ 2 / 4) := by linarith [Real.add_one_le_exp (z ^ 2 / 4)]
  calc |z| * Real.exp (-z ^ 2 / 2) ≤ Real.exp (z ^ 2 / 4) * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (-z ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring

private lemma mills_excess_integral_le {s : ℝ} (hs : 0 < s) :
    ∫ z in Set.Ici s, (z - s) * Real.exp (-z ^ 2 / 2) ≤
      (1 / s) * ∫ z in Set.Ici s, Real.exp (-z ^ 2 / 2) := by
  have hIoi_eq : ∀ f : ℝ → ℝ, ∫ z in Set.Ici s, f z = ∫ z in Set.Ioi s, f z := fun f ↦
    setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume)).symm
  rw [hIoi_eq, hIoi_eq]
  have hint_exp : IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) (Set.Ioi s) volume :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hint_mul : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z ^ 2 / 2)) (Set.Ioi s) volume :=
    integrable_mul_exp_neg_sq_div_two.integrableOn
  have harg_deriv : ∀ z : ℝ, HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-z) z := fun z ↦
    ((hasDerivAt_pow 2 z).neg.div_const (2 : ℝ)).congr_deriv (by ring)
  have hexp_lim : Tendsto (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
    have heq : (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) =
        (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun z : ℝ ↦ z ^ 2 / 2) :=
      funext fun z ↦ by congr 1; ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)
  have hI1 : ∫ z in Set.Ioi s, z * Real.exp (-z ^ 2 / 2) = Real.exp (-s ^ 2 / 2) := by
    have hd : ∀ z ∈ Set.Ici s,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) (z * Real.exp (-z ^ 2 / 2)) z :=
      fun z _ ↦ (((harg_deriv z).exp.const_mul (-1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by ring)).congr_deriv (by ring)
    have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun z hz ↦ mul_nonneg (hs.trans hz).le (Real.exp_pos _).le)
      (by simpa only [neg_zero] using hexp_lim.neg)
    simpa only [zero_sub, neg_neg] using hres
  have hI2 : ∫ z in Set.Ioi s, (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) =
      Real.exp (-s ^ 2 / 2) / s := by
    have hd : ∀ z ∈ Set.Ici s,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2) / x)
          ((1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2)) z := fun z hz ↦ by
      have hz0 : z ≠ 0 := (hs.trans_le hz).ne'
      have hnum : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) (z * Real.exp (-z ^ 2 / 2)) z :=
        (((harg_deriv z).exp.const_mul (-1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by ring)).congr_deriv (by ring)
      refine (hnum.div (hasDerivAt_id z) hz0).congr_deriv ?_
      simp only [id_eq]; field_simp [hz0]; ring
    have hlim2 : Tendsto (fun z : ℝ ↦ -Real.exp (-z ^ 2 / 2) / z) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hexp_lim.neg.mul tendsto_inv_atTop_zero
    have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun z _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) hlim2
    simpa only [zero_sub, neg_div, neg_neg] using hres
  have hint_mills : IntegrableOn (fun z : ℝ ↦ (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2))
      (Set.Ioi s) volume := by
    have hcont : ContinuousOn (fun z : ℝ ↦ (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2)) (Set.Ioi s) :=
      (continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
        fun z hz ↦ pow_ne_zero 2 (hs.trans hz).ne')).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn
    have hm : AEStronglyMeasurable (fun z : ℝ ↦ (1 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2))
        (volume.restrict (Set.Ioi s)) :=
      hcont.aestronglyMeasurable measurableSet_Ioi
    refine (hint_exp.const_mul (1 + 1 / s ^ 2)).mono' hm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    have hle : 1 / z ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs) (sq_le_sq' (by linarith [hs.le, hz.le]) hz.le)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hle) (Real.exp_pos _).le
  have hmono : Real.exp (-s ^ 2 / 2) / s ≤
      (1 + 1 / s ^ 2) * ∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2) := by
    rw [← hI2, ← integral_const_mul]
    refine setIntegral_mono_on hint_mills (hint_exp.const_mul (1 + 1 / s ^ 2))
      measurableSet_Ioi fun z hz ↦ ?_
    have hle : 1 / z ^ 2 ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs) (sq_le_sq' (by linarith [hs.le, hz.le]) hz.le)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hle) (Real.exp_pos _).le
  have hexp_le : Real.exp (-s ^ 2 / 2) ≤ (s + 1 / s) * ∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2) := by
    calc Real.exp (-s ^ 2 / 2) = s * (Real.exp (-s ^ 2 / 2) / s) := (mul_div_cancel₀ _ hs.ne').symm
      _ ≤ s * ((1 + 1 / s ^ 2) * ∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmono hs.le
      _ = (s + 1 / s) * ∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2) := by field_simp [hs.ne']
  have hsplit : ∫ z in Set.Ioi s, (z - s) * Real.exp (-z ^ 2 / 2) =
      Real.exp (-s ^ 2 / 2) - s * ∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2) := by
    rw [show (fun z : ℝ ↦ (z - s) * Real.exp (-z ^ 2 / 2)) =
        fun z ↦ z * Real.exp (-z ^ 2 / 2) - s * Real.exp (-z ^ 2 / 2) from funext fun z ↦ by ring,
      integral_sub hint_mul (hint_exp.const_mul s), hI1, integral_const_mul]
  rw [hsplit]
  linarith [hexp_le, add_mul s (1 / s) (∫ z in Set.Ioi s, Real.exp (-z ^ 2 / 2))]

end MillsOvershoot

/-- Uniform overshoot bound `ω_k ≤ 2` (`BddAbove`) on every stream `k : Fin 2` of the
multi-stream shifted Gaussian family. -/
theorem bddAbove_overshoot_multiGaussian (k : Fin 2) :
    BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement multiGaussianPre multiGaussianPost multiGaussianLam
          canonicalObs k 0 ω - t)
        ∂((canonicalPreChangeMeasure multiGaussianPre)[|{ω | t ≤ channelIncrement
          multiGaussianPre multiGaussianPost multiGaussianLam canonicalObs k 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < (canonicalPreChangeMeasure multiGaussianPre)
        {ω | t ≤ channelIncrement multiGaussianPre multiGaussianPost multiGaussianLam
          canonicalObs k 0 ω}}) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, ⟨ht_pos, hP_pos⟩, rfl⟩
  let P_inf := canonicalPreChangeMeasure multiGaussianPre
  let hM := isChangePointFamily_multiGaussian
  have := hM.prob_inf
  let Y := channelIncrement multiGaussianPre multiGaussianPost multiGaussianLam canonicalObs k 0
  let c : ℝ := (k : ℝ) + 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let s : ℝ := (t + c ^ 2 / 2) / c
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let E : Set (ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) := {ω | t ≤ Y ω}
  have hY_meas : Measurable Y := by
    dsimp only [Y]; rw [channelIncrement_def]
    exact (measurable_scusumIncrement _ _ _ _).comp (hM.measurable_obs k 0)
  have hE_meas : MeasurableSet E := hY_meas measurableSet_Ici
  have hP_real_pos : 0 < P_inf.real E := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]; exact ⟨hP_pos, measure_lt_top _ _⟩
  change ∫ ω, (Y ω - t) ∂(P_inf[|E]) ≤ 2
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, inv_mul_le_iff₀ hP_real_pos, mul_comm _ (2 : ℝ)]
  let E_x : Set (EuclideanSpace ℝ (Fin 1)) := {x | s ≤ x 0}
  have hE_pre : E = canonicalObs k 0 ⁻¹' E_x := by
    ext ω; simp only [E, E_x, mem_preimage, Set.mem_ofPred_eq, Y, channelIncrement_apply,
      scusumIncrement_apply, multiGaussianLam_def, one_mul, scoreDiff_multiGaussian]
    rw [show s ≤ canonicalObs k 0 ω 0 ↔ c * s ≤ c * canonicalObs k 0 ω 0 from
      (mul_le_mul_iff_right₀ hc_pos).symm,
      show c * s = t + c ^ 2 / 2 by dsimp [s]; field_simp [hc_pos.ne']]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hEx_meas : MeasurableSet E_x :=
    (Continuous.measurable (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) measurableSet_Ici
  let ρ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hP_eq : P_inf.real E = ρ * ∫ z in Set.Ici s, Real.exp (-z ^ 2 / 2) := by
    rw [← mul_one (P_inf.real E), ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator hE_meas, hE_pre]
    change ∫ ω, E_x.indicator (fun _ ↦ (1 : ℝ)) (canonicalObs k 0 ω) ∂P_inf = _
    rw [← integral_map (hM.measurable_obs k 0).aemeasurable
        (measurable_const.indicator hEx_meas).aestronglyMeasurable,
      hM.map_inf k 0, integral_densityMeasure (measurable_multiGaussianPre k)
        (multiGaussianPre_nonneg k)]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        E_x.indicator (fun _ ↦ (1 : ℝ)) x * multiGaussianPre k x) =
        fun x ↦ (Set.Ici s).indicator (fun z ↦ ρ * Real.exp (-z ^ 2 / 2))
          (euclid1Equiv x) := by
      ext x; simp only [euclid1Equiv_apply]
      by_cases hx : s ≤ x 0
      · have h1 : x ∈ E_x := hx
        have h2 : x 0 ∈ Set.Ici s := hx
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul, multiGaussianPre_def,
          isotropicGaussianDensity_unit_euclid1]
        simp [ρ]
      · have h1 : x ∉ E_x := hx
        have h2 : x 0 ∉ Set.Ici s := hx
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
    rw [hcomp, measurePreserving_euclid1Equiv.integral_comp' _,
      integral_indicator measurableSet_Ici, integral_const_mul]
  have hnum_eq : ∫ ω in E, (Y ω - t) ∂P_inf =
      c * ρ * ∫ z in Set.Ici s, (z - s) * Real.exp (-z ^ 2 / 2) := by
    rw [← integral_indicator hE_meas, hE_pre]
    have h_ind : ∀ ω, (canonicalObs k 0 ⁻¹' E_x).indicator (fun ω' ↦ Y ω' - t) ω =
        E_x.indicator (fun x ↦ c * (x 0 - s)) (canonicalObs k 0 ω) := fun ω ↦ by
      by_cases hω : canonicalObs k 0 ω ∈ E_x
      · rw [Set.indicator_of_mem (mem_preimage.mpr hω), Set.indicator_of_mem hω]
        simp only [Y, channelIncrement_apply, scusumIncrement_apply, multiGaussianLam_def,
          one_mul, scoreDiff_multiGaussian]
        rw [show c * (canonicalObs k 0 ω 0 - s) = c * canonicalObs k 0 ω 0 - c * s by ring,
          show c * s = t + c ^ 2 / 2 by dsimp [s]; field_simp [hc_pos.ne']]; ring
      · have hω' : ω ∉ canonicalObs k 0 ⁻¹' E_x := hω
        rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
    simp_rw [h_ind]
    have hm_f : Measurable (E_x.indicator fun x : EuclideanSpace ℝ (Fin 1) ↦ c * (x 0 - s)) :=
      (measurable_const.mul ((Continuous.measurable
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).sub measurable_const)).indicator hEx_meas
    rw [← integral_map (hM.measurable_obs k 0).aemeasurable hm_f.aestronglyMeasurable,
      hM.map_inf k 0, integral_densityMeasure (measurable_multiGaussianPre k)
        (multiGaussianPre_nonneg k)]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        E_x.indicator (fun x ↦ c * (x 0 - s)) x * multiGaussianPre k x) =
        fun x ↦ (Set.Ici s).indicator
          (fun z ↦ (c * ρ) * ((z - s) * Real.exp (-z ^ 2 / 2))) (euclid1Equiv x) := by
      ext x; simp only [euclid1Equiv_apply]
      by_cases hx : s ≤ x 0
      · have h1 : x ∈ E_x := hx
        have h2 : x 0 ∈ Set.Ici s := hx
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, multiGaussianPre_def,
          isotropicGaussianDensity_unit_euclid1]
        simp only [PiLp.zero_apply, sub_zero, ρ]; ring
      · have h1 : x ∉ E_x := hx
        have h2 : x 0 ∉ Set.Ici s := hx
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
    rw [hcomp, measurePreserving_euclid1Equiv.integral_comp' _,
      integral_indicator measurableSet_Ici, integral_const_mul]
  have hcs_le : c / s ≤ 2 := by
    have h2 : c ^ 2 / 2 < t + c ^ 2 / 2 := lt_add_of_pos_left _ ht_pos
    dsimp [s]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity), ← sq]
    nlinarith
  have hmills := mills_excess_integral_le hs_pos
  rw [hnum_eq, hP_eq]
  calc c * ρ * ∫ z in Set.Ici s, (z - s) * Real.exp (-z ^ 2 / 2)
      ≤ c * ρ * ((1 / s) * ∫ z in Set.Ici s, Real.exp (-z ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hmills (mul_nonneg hc_pos.le hρ_nn)
    _ = (c / s) * (ρ * ∫ z in Set.Ici s, Real.exp (-z ^ 2 / 2)) := by ring
    _ ≤ 2 * (ρ * ∫ z in Set.Ici s, Real.exp (-z ^ 2 / 2)) := by
        refine mul_le_mul_of_nonneg_right hcs_le ?_
        exact mul_nonneg hρ_nn (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ (Real.exp_pos _).le)

end MultiStreamGaussianModel

section JointInstantiation

/-- **Joint multi-stream non-vacuity of unified threshold calibration**: on the two-stream
shifted Gaussian family `multiGaussianPre`/`multiGaussianPost`, every false-isolation tolerance
`β > 0` admits `α₀ ∈ (0, 1]` such that `b(α) = log (2 / α)` places `(T(b), D)` inside
`diagnosisClass` for all `0 < α ≤ α₀`. -/
theorem exists_alpha_minScusum_mem_diagnosisClass_multiGaussian {β : ℝ} (hβ : 0 < β) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      (minScusumStoppingTime multiGaussianPre multiGaussianPost multiGaussianLam
          canonicalObs (Real.log ((Fintype.card (Fin 2) : ℝ) / α)),
        minScusumDiagnosis multiGaussianPre multiGaussianPost multiGaussianLam
          canonicalObs (Real.log ((Fintype.card (Fin 2) : ℝ) / α))) ∈
        diagnosisClass canonicalObs
          (isChangePointFamily_multiGaussian).measurable_obs
          (canonicalPreChangeMeasure multiGaussianPre)
          (canonicalChangePointMeasure multiGaussianPre multiGaussianPost) α β :=
  exists_alpha_minScusum_mem_diagnosisClass isChangePointFamily_multiGaussian
    hasHyvarinenRegularity_multiGaussian_ff hasHyvarinenRegularity_multiGaussian_fg
    fisherDivergence_multiGaussian_fg_pos (fun _ ↦ zero_lt_one)
    integral_exp_channelIncrement_multiGaussian_eq_one bddAbove_overshoot_multiGaussian
    hasHyvarinenRegularity_multiGaussian_gf hasHyvarinenRegularity_multiGaussian_gg
    fisherDivergence_multiGaussian_gf_pos integrable_posPart_sq_scoreDiff_multiGaussian hβ

/-- **Joint multi-stream non-vacuity of Lorden asymptotic delay optimality**: on the two-stream
shifted Gaussian family with `b(α) = log (2 / α)`, Lorden's delay satisfies Theorem 2 for every
stream `i : Fin 2` as `α → 0⁺`. -/
theorem tendsto_lordenDelay_log_div_multiGaussian (i : Fin 2) :
    Tendsto (fun α : ℝ ↦
        (lordenDelay canonicalObs (isChangePointFamily_multiGaussian).measurable_obs
          (canonicalChangePointMeasure multiGaussianPre multiGaussianPost) i
          (minScusumStoppingTime multiGaussianPre multiGaussianPost multiGaussianLam
            canonicalObs (Real.log ((Fintype.card (Fin 2) : ℝ) / α)))).toReal /
          (Real.log ((Fintype.card (Fin 2) : ℝ) / α) /
            (multiGaussianLam i * InformationTheory.fisherDivergence
              (multiGaussianPost i) (multiGaussianPre i))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_lordenDelay_log_div isChangePointFamily_multiGaussian
    (fun k _ ↦ hasHyvarinenRegularity_multiGaussian_ff k)
    (fun k _ ↦ hasHyvarinenRegularity_multiGaussian_fg k)
    (hasHyvarinenRegularity_multiGaussian_gf i) (hasHyvarinenRegularity_multiGaussian_gg i)
    zero_lt_one (fun _ _ ↦ zero_le_one) (fisherDivergence_multiGaussian_gf_pos i)

end JointInstantiation

end Papers.arxiv_2511_03967
