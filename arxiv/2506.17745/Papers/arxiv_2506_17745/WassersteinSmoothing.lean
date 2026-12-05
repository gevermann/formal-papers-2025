module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Moment Bounds, Dilation Homogeneity, and Uniform Ball Smoothing for `W₁`

Foundational `W₁` a priori bounds, positive dilation homogeneity, and uniform Euclidean ball
smoothing estimates supporting the proof of Theorem 1.1 in Sergey G. Bobkov and Friedrich Götze,
*A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745`), proven under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_17745.integrable_norm_of_hasMomentBound`,
  `Papers.arxiv_2506_17745.hasFiniteMoment_one_of_hasMomentBound`,
  `Papers.arxiv_2506_17745.wassersteinEDist_le_of_hasMomentBound`,
  `Papers.arxiv_2506_17745.wassersteinEDist_ne_top_of_hasMomentBound`,
  `Papers.arxiv_2506_17745.maxSlicedWassersteinEDist_ne_top_of_hasMomentBound`,
  `Papers.arxiv_2506_17745.maxSlicedWassersteinEDist_one_eq_iSup_sphere`:
  a priori moment bounds, finiteness, and unit-sphere characterization of max-sliced `W₁`.
- `Papers.arxiv_2506_17745.wassersteinEDist_map_smul`,
  `Papers.arxiv_2506_17745.maxSlicedWassersteinEDist_map_smul`,
  `Papers.arxiv_2506_17745.hasMomentBound_map_smul_inv`:
  positive dilation homogeneity for `W₁`, max-sliced `W₁`, and moment classes.
- `Papers.arxiv_2506_17745.ballDensity`, `Papers.arxiv_2506_17745.smoothedDensity`,
  `Papers.arxiv_2506_17745.abs_integral_mul_smoothedDensity_sub_le`,
  `Papers.arxiv_2506_17745.smoothedDensity_q_moment_le`,
  `Papers.arxiv_2506_17745.fourierTransformCW_smoothedDensity`:
  uniform ball smoothing kernel, `L¹`/`L²`/moment bounds, and Fourier transform factorization.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 1
  (lines 165–179): moment, scaling, and smoothing ingredients for Theorem 1.1.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators
open MeasureTheory Set

/-! ### Moment bounds, finiteness, and a priori `W₁` estimates -/

/-- A probability measure in `𝔓_q(b)` with `q > 1` has integrable Euclidean norm. -/
theorem integrable_norm_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q b μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ := by
  obtain ⟨_, hint, _⟩ := (hasMomentBound_iff q b μ).mp hμ
  refine (integrable_const (1 : ℝ) |>.add hint).mono' continuous_norm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  by_cases hx : ‖x‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg x) q]
  · push Not at hx
    have hpow : ‖x‖ ≤ ‖x‖ ^ q := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hq.le
    linarith

private theorem integral_norm_le_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q) (hb : 0 ≤ b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q b μ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂μ ≤ b := by
  have hnorm_int := integrable_norm_of_hasMomentBound hq hμ
  obtain ⟨_, hint, hbd⟩ := (hasMomentBound_iff q b μ).mp hμ
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [Real.zero_rpow hq0.ne'] at hbd
    have hzero : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂μ = 0 :=
      le_antisymm hbd (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) q)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) q) hint).mp hzero
    have hae_norm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)) q).ne' hx
    rw [integral_congr_ae hae_norm]; simp
  · have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ / b ≤ q⁻¹ * (‖x‖ / b) ^ q + (1 - q⁻¹) := fun x ↦ by
      have ht : 0 ≤ ‖x‖ / b := div_nonneg (norm_nonneg x) hb_pos.le
      have hy := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hq0.le)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le)) (Real.rpow_nonneg ht q)
        zero_le_one (by ring)
      simpa [Real.one_rpow, ← Real.rpow_mul ht, mul_inv_cancel₀ hq0.ne'] using hy
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ / b) ^ q) =
        fun x ↦ (b ^ q)⁻¹ * ‖x‖ ^ q := funext fun x ↦ by
      rw [Real.div_rpow (norm_nonneg x) hb_pos.le, div_eq_inv_mul]
    have hpow_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ / b) ^ q) μ := by
      rw [heq]; exact hint.const_mul _
    have hpow_le : ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ / b) ^ q ∂μ ≤ 1 := by
      rw [heq, integral_const_mul]
      calc (b ^ q)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂μ
          ≤ (b ^ q)⁻¹ * b ^ q :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Real.rpow_nonneg hb_pos.le q))
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hb_pos q).ne'
    have hle1 : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ / b ∂μ ≤ 1 := by
      calc ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ / b ∂μ
          ≤ ∫ x : EuclideanSpace ℝ (Fin d), (q⁻¹ * (‖x‖ / b) ^ q + (1 - q⁻¹)) ∂μ :=
            integral_mono (hnorm_int.div_const b)
              ((hpow_int.const_mul q⁻¹).add (integrable_const _)) hpt
        _ = q⁻¹ * (∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ / b) ^ q ∂μ) + (1 - q⁻¹) := by
            rw [integral_add (hpow_int.const_mul q⁻¹) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ q⁻¹ * 1 + (1 - q⁻¹) := by gcongr
        _ = 1 := by ring
    rw [integral_div] at hle1
    exact (div_le_one hb_pos).mp hle1

private theorem hasFiniteMoment_one_of_integrable_norm
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hnorm : Integrable (fun x : E ↦ ‖x‖) μ) :
    TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 μ]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  have heq : (fun y : E ↦ edist (0 : E) y) = fun y ↦ ‖‖y‖‖ₑ := funext fun y ↦ by
    rw [edist_zero_left, eNorm_norm, eNorm_eq_nnNorm]
  rw [heq]
  exact hnorm.2.ne

/-- A probability measure in `𝔓_q(b)` with `q > 1` has finite first Wasserstein moment. -/
theorem hasFiniteMoment_one_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q b μ) :
    TauCeti.HasFiniteMoment 1 μ := by
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q b μ).mp hμ).1
  exact hasFiniteMoment_one_of_integrable_norm (integrable_norm_of_hasMomentBound hq hμ)

private theorem hasFiniteMoment_one_directionalMarginal {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (θ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 1 (μ.directionalMarginal θ) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x θ) :=
    (continuous_id.inner continuous_const).measurable
  refine hasFiniteMoment_one_of_integrable_norm ?_
  rw [Measure.directionalMarginal_def,
    integrable_map_measure continuous_norm.aestronglyMeasurable hmeas.aemeasurable]
  refine ((hμ.memLp_id.integrable le_rfl).norm.const_mul ‖θ‖).mono'
    (continuous_norm.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, mul_comm ‖θ‖ ‖x‖]
  exact abs_real_inner_le_norm x θ

/-- A priori Kantorovich–Wasserstein bound on `𝔓_q(b)`: for `q > 1`, `b ≥ 0`, and
`μ, ν ∈ 𝔓_q(b)`, `W₁(μ, ν) ≤ 2 b`. -/
theorem wassersteinEDist_le_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q) (hb : 0 ≤ b)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasMomentBound q b μ) (hν : HasMomentBound q b ν) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (2 * b) := by
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q b μ).mp hμ).1
  have : IsProbabilityMeasure ν := ((hasMomentBound_iff q b ν).mp hν).1
  have hμ1 := hasFiniteMoment_one_of_hasMomentBound hq hμ
  have hν1 := hasFiniteMoment_one_of_hasMomentBound hq hν
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ1 hν1 0]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_le : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ ‖x‖ := fun x ↦ by
    simpa [hf0, Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
  calc (∫ x, f x ∂μ) - (∫ x, f x ∂ν)
      ≤ |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| := le_abs_self _
    _ ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ (∫ x, |f x| ∂μ) + (∫ x, |f x| ∂ν) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ ≤ (∫ x, ‖x‖ ∂μ) + (∫ x, ‖x‖ ∂ν) :=
        add_le_add (integral_mono (hμ1.integrable_of_lipschitzWith hf).abs
          (integrable_norm_of_hasMomentBound hq hμ) hf_le)
          (integral_mono (hν1.integrable_of_lipschitzWith hf).abs
            (integrable_norm_of_hasMomentBound hq hν) hf_le)
    _ ≤ b + b := add_le_add (integral_norm_le_of_hasMomentBound hq hb hμ)
        (integral_norm_le_of_hasMomentBound hq hb hν)
    _ = 2 * b := by ring

/-- Finiteness of `W₁(μ, ν)` for probability measures in `𝔓_q(b)` with `q > 1` and `b ≥ 0`. -/
theorem wassersteinEDist_ne_top_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q) (hb : 0 ≤ b)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasMomentBound q b μ) (hν : HasMomentBound q b ν) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_le_of_hasMomentBound hq hb hμ hν)

/-- Finiteness of `MeasureTheory.maxSlicedWassersteinEDist 1 μ ν` for `μ, ν ∈ 𝔓_q(b)` with
`q > 1` and `b ≥ 0`. -/
theorem maxSlicedWassersteinEDist_ne_top_of_hasMomentBound {d : ℕ} {q b : ℝ} (hq : 1 < q)
    (hb : 0 ≤ b) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasMomentBound q b μ) (hν : HasMomentBound q b ν) :
    MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≠ ⊤ := by
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q b μ).mp hμ).1
  have : IsProbabilityMeasure ν := ((hasMomentBound_iff q b ν).mp hν).1
  exact ne_top_of_le_ne_top (wassersteinEDist_ne_top_of_hasMomentBound hq hb hμ hν)
    (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure 1 μ ν)

/-! ### Dilation homogeneity of `W₁` and max-sliced `W₁` -/

private theorem isProbabilityMeasure_map_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (μ.map (fun x : E ↦ a • x)) :=
  ⟨by rw [Measure.map_apply (continuous_const_smul a).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private theorem hasFiniteMoment_one_map_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (a : ℝ) :
    TauCeti.HasFiniteMoment 1 (μ.map (fun x : E ↦ a • x)) := by
  have : IsProbabilityMeasure (μ.map (fun x : E ↦ a • x)) := isProbabilityMeasure_map_smul μ a
  refine hasFiniteMoment_one_of_integrable_norm ?_
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable
    (continuous_const_smul a).measurable.aemeasurable]
  change Integrable (fun x : E ↦ ‖a • x‖) μ
  rw [show (fun x : E ↦ ‖a • x‖) = fun x ↦ |a| * ‖x‖ from
    funext fun x ↦ by rw [norm_smul, Real.norm_eq_abs]]
  exact (hμ.memLp_id.integrable le_rfl).norm.const_mul |a|

private theorem wassersteinEDist_map_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {a : ℝ} (ha : 0 < a) :
    TauCeti.wassersteinEDist 1 (μ.map (fun x : E ↦ a • x)) (ν.map (fun x : E ↦ a • x)) ≤
      ENNReal.ofReal a * TauCeti.wassersteinEDist 1 μ ν := by
  have hmeas : Measurable (fun x : E ↦ a • x) := (continuous_const_smul a).measurable
  have : IsProbabilityMeasure (μ.map (fun x : E ↦ a • x)) := isProbabilityMeasure_map_smul μ a
  have : IsProbabilityMeasure (ν.map (fun x : E ↦ a • x)) := isProbabilityMeasure_map_smul ν a
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
      (hasFiniteMoment_one_map_smul hμ a) (hasFiniteMoment_one_map_smul hν a) 0,
    TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν 0]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hf0 ↦ ?_
  let g : E → ℝ := fun x ↦ a⁻¹ * f (a • x)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [g, NNReal.coe_one, one_mul, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have hdist : |f (a • x) - f (a • y)| ≤ a * dist x y := by
      have h := hf.dist_le_mul (a • x) (a • y)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg ha.le] at h
      simpa [dist_eq_norm] using h
    calc a⁻¹ * |f (a • x) - f (a • y)| ≤ a⁻¹ * (a * dist x y) := by gcongr
      _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hsub : (∫ y, f y ∂(μ.map (fun x : E ↦ a • x))) -
      (∫ y, f y ∂(ν.map (fun x : E ↦ a • x))) = a * ((∫ x, g x ∂μ) - (∫ x, g x ∂ν)) := by
    rw [integral_map hmeas.aemeasurable hf.continuous.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hf.continuous.aestronglyMeasurable,
      show ∫ x, g x ∂μ = a⁻¹ * ∫ x, f (a • x) ∂μ from integral_const_mul a⁻¹ _,
      show ∫ x, g x ∂ν = a⁻¹ * ∫ x, f (a • x) ∂ν from integral_const_mul a⁻¹ _,
      ← mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [hsub, ENNReal.ofReal_mul ha.le]
  gcongr
  exact le_iSup_of_le g (le_iSup_of_le hg_lip (le_iSup_of_le (by simp [g, hf0]) le_rfl))

private theorem wassersteinEDist_map_smul_gen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {a : ℝ} (ha : 0 < a) :
    TauCeti.wassersteinEDist 1 (μ.map (fun x : E ↦ a • x)) (ν.map (fun x : E ↦ a • x)) =
      ENNReal.ofReal a * TauCeti.wassersteinEDist 1 μ ν := by
  refine le_antisymm (wassersteinEDist_map_smul_le hμ hν ha) ?_
  have : IsProbabilityMeasure (μ.map (fun x : E ↦ a • x)) := isProbabilityMeasure_map_smul μ a
  have : IsProbabilityMeasure (ν.map (fun x : E ↦ a • x)) := isProbabilityMeasure_map_smul ν a
  have hcomp : ∀ ρ : Measure E,
      (ρ.map (fun x : E ↦ a • x)).map (fun x : E ↦ a⁻¹ • x) = ρ := fun ρ ↦ by
    rw [Measure.map_map (continuous_const_smul a⁻¹).measurable
        (continuous_const_smul a).measurable,
      show (fun x : E ↦ a⁻¹ • x) ∘ (fun x : E ↦ a • x) = id from funext fun x ↦ by
        simp [smul_smul, inv_mul_cancel₀ ha.ne'], Measure.map_id]
  have hrev := wassersteinEDist_map_smul_le
    (hasFiniteMoment_one_map_smul hμ a) (hasFiniteMoment_one_map_smul hν a) (inv_pos.mpr ha)
  rw [hcomp μ, hcomp ν] at hrev
  have hmul := mul_le_mul_right hrev (ENNReal.ofReal a)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
    one_mul] at hmul

/-- Positive dilation homogeneity of `W₁` on `ℝ^d`:
`W₁(μ_a, ν_a) = a · W₁(μ, ν)` for `a > 0`. -/
theorem wassersteinEDist_map_smul {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {a : ℝ} (ha : 0 < a) :
    TauCeti.wassersteinEDist 1
        (μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ a • x))
        (ν.map (fun x : EuclideanSpace ℝ (Fin d) ↦ a • x)) =
      ENNReal.ofReal a * TauCeti.wassersteinEDist 1 μ ν :=
  wassersteinEDist_map_smul_gen hμ hν ha

/-- Unit-sphere characterization of `MeasureTheory.maxSlicedWassersteinEDist 1` on `ℝ^d`:
for probability measures `μ, ν` with finite first moments, the closed unit-ball supremum equals
the unit-sphere supremum `sup_{|θ| = 1} W₁(μ_θ, ν_θ)` appearing in eq. `(1.1)`. -/
theorem maxSlicedWassersteinEDist_one_eq_iSup_sphere {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    MeasureTheory.maxSlicedWassersteinEDist 1 μ ν =
      ⨆ (θ : EuclideanSpace ℝ (Fin d)) (_ : ‖θ‖ = 1),
        TauCeti.wassersteinEDist 1 (μ.directionalMarginal θ) (ν.directionalMarginal θ) := by
  rw [MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup₂_le fun θ hθ ↦
    le_iSup₂_of_le θ hθ.le (by
      simp_rw [Measure.directionalMarginal_def, real_inner_comm]; exact le_rfl))
  by_cases hu0 : u = 0
  · subst hu0
    have hmap : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        ρ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin d)) x) =
          Measure.dirac 0 := fun ρ _ ↦ by
      simp_rw [inner_zero_left]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap μ, hmap ν, TauCeti.wassersteinEDist_self]
    exact bot_le
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let θ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have hθ : ‖θ‖ = 1 := by simp [θ, norm_smul, inv_mul_cancel₀ hnu.ne']
    have hmap : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
        ρ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x) =
          (ρ.directionalMarginal θ).map (fun s : ℝ ↦ ‖u‖ • s) := fun ρ ↦ by
      have hmeas_θ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x θ) :=
        (continuous_id.inner continuous_const).measurable
      rw [Measure.directionalMarginal_def,
        Measure.map_map (continuous_const_smul ‖u‖).measurable hmeas_θ]
      congr 1; funext x
      simp [θ, inner_smul_right, smul_eq_mul, real_inner_comm, ← mul_assoc,
        mul_inv_cancel₀ hnu.ne']
    rw [hmap μ, hmap ν,
      wassersteinEDist_map_smul_gen
        (hasFiniteMoment_one_directionalMarginal hμ θ)
        (hasFiniteMoment_one_directionalMarginal hν θ) hnu]
    calc ENNReal.ofReal ‖u‖ *
          TauCeti.wassersteinEDist 1 (μ.directionalMarginal θ) (ν.directionalMarginal θ)
        ≤ 1 * TauCeti.wassersteinEDist 1 (μ.directionalMarginal θ) (ν.directionalMarginal θ) :=
          mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hu) _
      _ = TauCeti.wassersteinEDist 1 (μ.directionalMarginal θ) (ν.directionalMarginal θ) :=
          one_mul _
      _ ≤ ⨆ (θ' : EuclideanSpace ℝ (Fin d)) (_ : ‖θ'‖ = 1),
            TauCeti.wassersteinEDist 1 (μ.directionalMarginal θ') (ν.directionalMarginal θ') :=
          le_iSup₂_of_le θ hθ le_rfl

/-- Positive dilation homogeneity of max-sliced `W₁` on `ℝ^d`:
`maxSlicedWassersteinEDist 1 (μ_a) (ν_a) = a · maxSlicedWassersteinEDist 1 μ ν` for `a > 0`. -/
theorem maxSlicedWassersteinEDist_map_smul {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {a : ℝ} (ha : 0 < a) :
    MeasureTheory.maxSlicedWassersteinEDist 1
        (μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ a • x))
        (ν.map (fun x : EuclideanSpace ℝ (Fin d) ↦ a • x)) =
      ENNReal.ofReal a * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
  have hdir : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)),
      (ρ.map (fun x ↦ a • x)).map (fun x ↦ inner ℝ u x) =
        (ρ.map (fun x ↦ inner ℝ u x)).map (fun s : ℝ ↦ a • s) := fun ρ u ↦ by
    have hmeas_u : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x) :=
      (continuous_const.inner continuous_id).measurable
    rw [Measure.map_map hmeas_u (continuous_const_smul a).measurable,
      Measure.map_map (continuous_const_smul a).measurable hmeas_u]
    congr 1; funext x; simp [inner_smul_right, smul_eq_mul]
  rw [MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner,
    MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner]
  simp_rw [hdir]; rw [ENNReal.mul_iSup]
  refine iSup_congr fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have hcomm : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      ρ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x) = ρ.directionalMarginal u :=
    fun ρ ↦ by simp_rw [Measure.directionalMarginal_def, real_inner_comm]
  rw [hcomm μ, hcomm ν]
  exact wassersteinEDist_map_smul_gen
    (hasFiniteMoment_one_directionalMarginal hμ u)
    (hasFiniteMoment_one_directionalMarginal hν u) ha

/-- Rescaling a measure in `𝔓_q(b)` (`b > 0`) by `b⁻¹` places it in the unit-scale class
`𝔓_q(1)`. -/
theorem hasMomentBound_map_smul_inv {d : ℕ} {q b : ℝ} (hq : 1 < q) (hb : 0 < b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q b μ) :
    HasMomentBound q 1 (μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ b⁻¹ • x)) := by
  obtain ⟨_, hint, hbd⟩ := (hasMomentBound_iff q b μ).mp hμ
  rw [hasMomentBound_iff]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ b⁻¹ • x) :=
    (continuous_const_smul b⁻¹).measurable
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖b⁻¹ • x‖ ^ q) =
      fun x ↦ (b ^ q)⁻¹ * ‖x‖ ^ q := funext fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
      Real.mul_rpow (inv_nonneg.mpr hb.le) (norm_nonneg x), Real.inv_rpow hb.le]
  refine ⟨isProbabilityMeasure_map_smul μ b⁻¹, ?_, ?_⟩
  · rw [integrable_map_measure hcont.aestronglyMeasurable hmeas.aemeasurable]
    change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖b⁻¹ • x‖ ^ q) μ
    rw [heq]; exact hint.const_mul _
  · rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, Real.one_rpow, heq,
      integral_const_mul]
    calc (b ^ q)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂μ
        ≤ (b ^ q)⁻¹ * b ^ q :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Real.rpow_nonneg hb.le q))
      _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hb q).ne'

/-! ### Uniform ball smoothing kernel and smoothed density -/

/-- Normalized uniform probability density on the closed Euclidean ball of radius `ε` in `ℝ^d`. -/
noncomputable def ballDensity (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε ^ d * unitBallVol d)⁻¹ *
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional formula for `ballDensity`. -/
theorem ballDensity_def (d : ℕ) (ε : ℝ) :
    ballDensity d ε = fun x : EuclideanSpace ℝ (Fin d) ↦
      (ε ^ d * unitBallVol d)⁻¹ *
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- Pointwise evaluation formula for `ballDensity`. -/
theorem ballDensity_apply (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballDensity d ε x = (ε ^ d * unitBallVol d)⁻¹ *
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [ballDensity]

/-- Lebesgue density obtained by convolving a measure `μ` on `ℝ^d` with `ballDensity d ε`. -/
noncomputable def smoothedDensity {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d), ballDensity d ε (x - y) ∂μ

/-- Definitional formula for `smoothedDensity`. -/
theorem smoothedDensity_def {d : ℕ} (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    smoothedDensity ε μ = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), ballDensity d ε (x - y) ∂μ := by
  rfl

/-- Pointwise evaluation formula for `smoothedDensity`. -/
theorem smoothedDensity_apply {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedDensity ε μ x = ∫ y : EuclideanSpace ℝ (Fin d), ballDensity d ε (x - y) ∂μ := by
  rw [smoothedDensity]

private theorem volume_closedBall_toReal_cw {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
      r ^ d * unitBallVol d := by
  rw [unitBallVol_def, Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) hr,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr d)]

private theorem ballDensity_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ballDensity d ε x := by
  have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
  unfold ballDensity
  refine mul_nonneg (inv_nonneg.mpr hvol.le) ?_
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε <;> simp [hx]

private theorem ballDensity_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballDensity d ε x ≤ (ε ^ d * unitBallVol d)⁻¹ := by
  have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
  unfold ballDensity
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx, mul_zero]; exact inv_nonneg.mpr hvol.le

private theorem ballDensity_eq_zero_of_norm_gt {d : ℕ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ε < ‖x‖) : ballDensity d ε x = 0 := by
  unfold ballDensity
  have hmem : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simp [hmem]

private theorem measurable_ballDensity (d : ℕ) (ε : ℝ) : Measurable (ballDensity d ε) :=
  measurable_const.mul (measurable_const.indicator measurableSet_closedBall)

/-- The uniform ball smoothing kernel `ballDensity d ε` is Lebesgue integrable. -/
theorem integrable_ballDensity {d : ℕ} {ε : ℝ} : Integrable (ballDensity d ε) volume := by
  unfold ballDensity
  exact ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
    measurableSet_closedBall).const_mul _

/-- For `ε > 0`, `ballDensity d ε` belongs to `L²(volume)`. -/
theorem memLp_two_ballDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    MemLp (ballDensity d ε) 2 volume := by
  have hint := integrable_ballDensity (d := d) (ε := ε)
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  refine (hint.const_mul (ε ^ d * unitBallVol d)⁻¹).mono'
    (hint.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  have hnn := ballDensity_nonneg hε x
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn, sq]
  exact mul_le_mul_of_nonneg_right (ballDensity_le hε x) hnn

private theorem integral_ballDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin d), ballDensity d ε x = 1 := by
  have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
  unfold ballDensity
  rw [integral_const_mul, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
    mul_one, Measure.real, volume_closedBall_toReal_cw hε.le, inv_mul_cancel₀ hvol.ne']

private theorem lintegral_enorm_ballDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖ballDensity d ε z‖ₑ = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_ballDensity (d := d) (ε := ε))
    (ae_of_all _ (ballDensity_nonneg hε))
  rw [integral_ballDensity hε, ENNReal.ofReal_one] at h1
  rw [h1]
  exact lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (ballDensity_nonneg hε z)

/-- Exact `L²` norm squared of `ballDensity d ε` for `ε > 0`. -/
theorem integral_ballDensity_sq {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin d), (ballDensity d ε x) ^ 2 = (ε ^ d * unitBallVol d)⁻¹ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballDensity d ε x) ^ 2) =
      fun x ↦ (ε ^ d * unitBallVol d)⁻¹ * ballDensity d ε x := funext fun x ↦ by
    unfold ballDensity
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε <;>
      simp [hx, sq, mul_assoc]
  rw [heq, integral_const_mul, integral_ballDensity hε, mul_one]

private theorem integrable_ballDensity_sub {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ballDensity d ε (x - y)) μ :=
  Integrable.of_bound
    ((measurable_ballDensity d ε).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ε ^ d * unitBallVol d)⁻¹ (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (ballDensity_nonneg hε _)]; exact ballDensity_le hε _)

/-- Nonnegativity of `smoothedDensity ε μ` for `ε > 0`. -/
theorem smoothedDensity_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothedDensity ε μ x :=
  integral_nonneg fun y ↦ ballDensity_nonneg hε (x - y)

private theorem smoothedDensity_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedDensity ε μ x ≤ (ε ^ d * unitBallVol d)⁻¹ := by
  unfold smoothedDensity
  calc ∫ y, ballDensity d ε (x - y) ∂μ
      ≤ ∫ _y, (ε ^ d * unitBallVol d)⁻¹ ∂μ :=
        integral_mono (integrable_ballDensity_sub hε μ x) (integrable_const _)
          fun y ↦ ballDensity_le hε _
    _ = (ε ^ d * unitBallVol d)⁻¹ := by rw [integral_const, probReal_univ, one_smul]

/-- Strong measurability of `smoothedDensity ε μ` for a finite measure `μ`. -/
theorem stronglyMeasurable_smoothedDensity {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    StronglyMeasurable (smoothedDensity ε μ) :=
  ((measurable_ballDensity d ε).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
    |>.integral_prod_right'

private theorem integrable_prod_ballDensity_sub {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ballDensity d ε (p.1 - p.2)) (volume.prod μ) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ballDensity d ε (p.1 - p.2)) :=
    (measurable_ballDensity d ε).comp (measurable_fst.sub measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖ballDensity d ε (x - y)‖ₑ ∂volume = 1 := fun y ↦ by
    rw [lintegral_sub_right_eq_self (fun z ↦ ‖ballDensity d ε z‖ₑ) y,
      lintegral_enorm_ballDensity hε]
  simp_rw [hinner]; simp

/-- Integrability of `smoothedDensity ε μ` with respect to Lebesgue measure for `ε > 0`. -/
theorem integrable_smoothedDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Integrable (smoothedDensity ε μ) volume :=
  (integrable_prod_ballDensity_sub hε μ).integral_prod_left

/-- For `ε > 0` and probability measure `μ`, `smoothedDensity ε μ` belongs to `L²(volume)`. -/
theorem memLp_two_smoothedDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    MemLp (smoothedDensity ε μ) 2 volume := by
  have hint := integrable_smoothedDensity hε μ
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  refine (hint.const_mul (ε ^ d * unitBallVol d)⁻¹).mono'
    (hint.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  have hnn := smoothedDensity_nonneg hε μ x
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn, sq]
  exact mul_le_mul_of_nonneg_right (smoothedDensity_le hε μ x) hnn

/-- Total Lebesgue integral of `smoothedDensity ε μ` equals `1` for `ε > 0`. -/
theorem integral_smoothedDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∫ x : EuclideanSpace ℝ (Fin d), smoothedDensity ε μ x = 1 := by
  unfold smoothedDensity
  rw [integral_integral_swap (integrable_prod_ballDensity_sub hε μ)]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x : EuclideanSpace ℝ (Fin d), ballDensity d ε (x - y) = 1 := fun y ↦ by
    rw [integral_sub_right_eq_self (ballDensity d ε) y, integral_ballDensity hε]
  simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]

private theorem integrable_prod_mul_ballDensity_of_growth {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_int : Integrable h μ)
    (hbound : ∀ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ ≤ ε → |g x| ≤ h y) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 * ballDensity d ε (p.1 - p.2)) (volume.prod μ) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 * ballDensity d ε (p.1 - p.2)) :=
    (hg_meas.comp measurable_fst).mul
      ((measurable_ballDensity d ε).comp (measurable_fst.sub measurable_snd))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hh_int.2
  calc ∫⁻ x, ‖g x * ballDensity d ε (x - y)‖ₑ ∂volume
      ≤ ∫⁻ x, ‖h y‖ₑ * ‖ballDensity d ε (x - y)‖ₑ ∂volume := lintegral_mono fun x ↦ by
        rw [eNorm_mul]
        by_cases hxy : ‖x - y‖ ≤ ε
        · refine mul_le_mul_left ?_ _
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hbound x y hxy).trans (le_abs_self _))
        · push Not at hxy; rw [ballDensity_eq_zero_of_norm_gt hxy]; simp
    _ = ‖h y‖ₑ * ∫⁻ x, ‖ballDensity d ε (x - y)‖ₑ ∂volume := lintegral_const_mul _
        ((measurable_ballDensity d ε).comp (measurable_id.sub measurable_const)).eNorm
    _ = ‖h y‖ₑ := by
        rw [lintegral_sub_right_eq_self (fun z ↦ ‖ballDensity d ε z‖ₑ) y,
          lintegral_enorm_ballDensity hε, mul_one]

private theorem integral_mul_smoothedDensity_eq {d : ℕ} {ε : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 * ballDensity d ε (p.1 - p.2)) (volume.prod μ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g x * smoothedDensity ε μ x) volume ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫ z : EuclideanSpace ℝ (Fin d), g (z + y) * ballDensity d ε z) μ ∧
      ∫ x : EuclideanSpace ℝ (Fin d), g x * smoothedDensity ε μ x =
        ∫ y : EuclideanSpace ℝ (Fin d),
          (∫ z : EuclideanSpace ℝ (Fin d), g (z + y) * ballDensity d ε z) ∂μ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ g x * smoothedDensity ε μ x) =
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), g x * ballDensity d ε (x - y) ∂μ :=
    funext fun x ↦ by unfold smoothedDensity; rw [integral_const_mul]
  have hshift : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x : EuclideanSpace ℝ (Fin d), g x * ballDensity d ε (x - y) =
        ∫ z : EuclideanSpace ℝ (Fin d), g (z + y) * ballDensity d ε z := fun y ↦ by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ g x * ballDensity d ε (x - y)) y).symm
  refine ⟨by rw [heq]; exact hprod.integral_prod_left,
    hprod.integral_prod_right.congr (ae_of_all _ hshift), ?_⟩
  rw [heq, integral_integral_swap hprod]
  exact integral_congr_ae (ae_of_all _ hshift)

/-- Smoothing error bound for `1`-Lipschitz functions against `smoothedDensity ε μ`:
integrability of `u * smoothedDensity ε μ` and `|∫ u · smoothedDensity ε μ - ∫ u dμ| ≤ ε`. -/
theorem abs_integral_mul_smoothedDensity_sub_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hnorm : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzWith 1 u) (hu0 : u 0 = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u x * smoothedDensity ε μ x) volume ∧
      |(∫ x : EuclideanSpace ℝ (Fin d), u x * smoothedDensity ε μ x) -
          (∫ y : EuclideanSpace ℝ (Fin d), u y ∂μ)| ≤ ε := by
  have hu_le : ∀ x : EuclideanSpace ℝ (Fin d), |u x| ≤ ‖x‖ := fun x ↦ by
    simpa [hu0, Real.dist_eq, dist_zero_right] using hu.dist_le_mul x 0
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u p.1 * ballDensity d ε (p.1 - p.2)) (volume.prod μ) :=
    integrable_prod_mul_ballDensity_of_growth hε hu.continuous.measurable
      (hnorm.add (integrable_const ε)) fun x y hxy ↦ by
        calc |u x| ≤ ‖x‖ := hu_le x
          _ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + ε := by linarith
  obtain ⟨hint, hF_int, hswap⟩ := integral_mul_smoothedDensity_eq (g := u) hprod
  refine ⟨hint, ?_⟩
  have hu_int_μ : Integrable u μ :=
    hnorm.mono' hu.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hu_le y)
  rw [hswap, ← integral_sub hF_int hu_int_μ]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      |(∫ z : EuclideanSpace ℝ (Fin d), u (z + y) * ballDensity d ε z) - u y| ≤ ε := fun y ↦ by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ u (z + y) * ballDensity d ε z)
        volume :=
      ((integrable_ballDensity (d := d) (ε := ε)).const_mul (‖y‖ + ε)).mono'
        ((hu.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
          (measurable_ballDensity d ε).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ballDensity_nonneg hε z)]
        by_cases hz : ‖z‖ ≤ ε
        · refine mul_le_mul_of_nonneg_right ?_ (ballDensity_nonneg hε z)
          calc |u (z + y)| ≤ ‖z + y‖ := hu_le (z + y)
            _ ≤ ‖z‖ + ‖y‖ := norm_add_le z y
            _ ≤ ‖y‖ + ε := by linarith
        · push Not at hz; rw [ballDensity_eq_zero_of_norm_gt hz, mul_zero, mul_zero])
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ u y * ballDensity d ε z) volume :=
      (integrable_ballDensity (d := d) (ε := ε)).const_mul (u y)
    have huy : u y = ∫ z : EuclideanSpace ℝ (Fin d), u y * ballDensity d ε z := by
      rw [integral_const_mul, integral_ballDensity hε, mul_one]
    conv_lhs => rw [huy]
    rw [← integral_sub h1 h2]
    calc |∫ z, (u (z + y) * ballDensity d ε z - u y * ballDensity d ε z)|
        ≤ ∫ z, |u (z + y) * ballDensity d ε z - u y * ballDensity d ε z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ε * ballDensity d ε z :=
          integral_mono (h1.sub h2).abs ((integrable_ballDensity (d := d) (ε := ε)).const_mul ε)
            fun z ↦ by
              rw [← sub_mul, abs_mul, abs_of_nonneg (ballDensity_nonneg hε z)]
              by_cases hz : ‖z‖ ≤ ε
              · refine mul_le_mul_of_nonneg_right ?_ (ballDensity_nonneg hε z)
                have hlip := hu.dist_le_mul (z + y) y
                simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_right] at hlip
                exact hlip.trans hz
              · push Not at hz; rw [ballDensity_eq_zero_of_norm_gt hz, mul_zero, mul_zero]
      _ = ε := by rw [integral_const_mul, integral_ballDensity hε, mul_one]
  calc |∫ y, ((∫ z, u (z + y) * ballDensity d ε z) - u y) ∂μ|
      ≤ ∫ y, |(∫ z, u (z + y) * ballDensity d ε z) - u y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, ε ∂μ := integral_mono (hF_int.sub hu_int_μ).abs (integrable_const ε) hpt
    _ = ε := by rw [integral_const, probReal_univ, one_smul]

private theorem rpow_add_le_two_rpow_mul {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hj := (convexOn_rpow hq).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hj
  have h2pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hmul := mul_le_mul_of_nonneg_left hj h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
  have hpow : (2 : ℝ) ^ q * (1 / 2 : ℝ) = 2 ^ (q - 1) := by
    rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num), sub_eq_add_neg]
  linarith [show 2 ^ q * ((1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q) =
    2 ^ (q - 1) * (a ^ q + b ^ q) by rw [← hpow]; ring]

/-- Moment bound for `smoothedDensity ε μ`: for `μ ∈ 𝔓_q(1)` and `0 < ε ≤ 1`,
`∫ ‖x‖^q smoothedDensity ε μ(x) dx ≤ 2^q`. -/
theorem smoothedDensity_q_moment_le {d : ℕ} {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q 1 μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * smoothedDensity ε μ x) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q * smoothedDensity ε μ x ≤ 2 ^ q := by
  obtain ⟨_, hint, hbd⟩ := (hasMomentBound_iff q 1 μ).mp hμ
  rw [Real.one_rpow] at hbd
  have hcont_q : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
  have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      2 ^ (q - 1) * (‖y‖ ^ q + 1)) μ := (hint.add (integrable_const 1)).const_mul _
  have hnorm_bound : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ ε →
      ‖u + v‖ ^ q ≤ 2 ^ (q - 1) * (‖v‖ ^ q + 1) := fun u v hu ↦ by
    calc ‖u + v‖ ^ q ≤ (‖v‖ + 1) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le u v).trans (by linarith)) (by linarith)
      _ ≤ 2 ^ (q - 1) * (‖v‖ ^ q + 1 ^ q) :=
          rpow_add_le_two_rpow_mul hq.le (norm_nonneg v) zero_le_one
      _ = 2 ^ (q - 1) * (‖v‖ ^ q + 1) := by rw [Real.one_rpow]
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ q * ballDensity d ε (p.1 - p.2)) (volume.prod μ) :=
    integrable_prod_mul_ballDensity_of_growth hε0 hcont_q.measurable hdom_int fun x y hxy ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
      simpa [sub_add_cancel] using hnorm_bound (x - y) y hxy
  obtain ⟨hint_sm, hswap⟩ :=
    integral_mul_smoothedDensity_eq (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) hprod
  refine ⟨hint_sm, ?_⟩
  rw [hswap.2]
  have hF_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z + y‖ ^ q * ballDensity d ε z) μ :=
    hprod.integral_prod_right.congr (ae_of_all _ fun y ↦ by
      simpa [add_sub_cancel_right] using
        (integral_add_right_eq_self (μ := volume)
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q * ballDensity d ε (x - y)) y).symm)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z + y‖ ^ q * ballDensity d ε z ≤
        2 ^ (q - 1) * (‖y‖ ^ q + 1) := fun y ↦ by
    have hle_z : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖z + y‖ ^ q * ballDensity d ε z ≤ (2 ^ (q - 1) * (‖y‖ ^ q + 1)) * ballDensity d ε z :=
      fun z ↦ by
        by_cases hz : ‖z‖ ≤ ε
        · exact mul_le_mul_of_nonneg_right (hnorm_bound z y hz) (ballDensity_nonneg hε0 z)
        · push Not at hz; rw [ballDensity_eq_zero_of_norm_gt hz, mul_zero, mul_zero]
    have hz_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z + y‖ ^ q * ballDensity d ε z) volume :=
      ((integrable_ballDensity (d := d) (ε := ε)).const_mul _).mono'
        ((hcont_q.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
          (measurable_ballDensity d ε).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (ballDensity_nonneg hε0 z))]; exact hle_z z)
    calc ∫ z, ‖z + y‖ ^ q * ballDensity d ε z
        ≤ ∫ z, (2 ^ (q - 1) * (‖y‖ ^ q + 1)) * ballDensity d ε z :=
          integral_mono hz_int ((integrable_ballDensity (d := d) (ε := ε)).const_mul _) hle_z
      _ = 2 ^ (q - 1) * (‖y‖ ^ q + 1) := by
          rw [integral_const_mul, integral_ballDensity hε0, mul_one]
  calc ∫ y, (∫ z, ‖z + y‖ ^ q * ballDensity d ε z) ∂μ
      ≤ ∫ y, 2 ^ (q - 1) * (‖y‖ ^ q + 1) ∂μ := integral_mono hF_int hdom_int hpt
    _ = 2 ^ (q - 1) * ((∫ y, ‖y‖ ^ q ∂μ) + 1) := by
        rw [integral_const_mul, integral_add hint (integrable_const 1), integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 ^ (q - 1) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
    _ = 2 ^ q := by
        rw [show (1 : ℝ) + 1 = 2 ^ (1 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]

/-- Fourier transform of the smoothed density factorizes as the characteristic function of `μ`
times the Fourier transform of `ballDensity d ε`. -/
theorem fourierTransformCW_smoothedDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (t : EuclideanSpace ℝ (Fin d)) :
    fourierTransformCW (smoothedDensity ε μ) t =
      charFun μ t * fourierTransformCW (ballDensity d ε) t := by
  rw [fourierTransformCW_def]
  have hprod_c : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ t p.1 : ℂ)) * (ballDensity d ε (p.1 - p.2) : ℂ))
      (volume.prod μ) := by
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (inner ℝ t p.1 : ℂ)) * (ballDensity d ε (p.1 - p.2) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_ballDensity d ε).comp (measurable_fst.sub measurable_snd)))
    refine (integrable_prod_ballDensity_sub hε μ).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (ballDensity_nonneg hε _)]
  have hrewrite : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (smoothedDensity ε μ x : ℂ)) =
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ballDensity d ε (x - y) : ℂ) ∂μ :=
    funext fun x ↦ by
      unfold smoothedDensity
      have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_ballDensity_sub hε μ x)
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm, ← integral_const_mul]
  rw [hrewrite, integral_integral_swap hprod_c]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ballDensity d ε (x - y) : ℂ) =
      Complex.exp ((inner ℝ y t : ℂ) * Complex.I) * fourierTransformCW (ballDensity d ε) t :=
    fun y ↦ by
      rw [← integral_add_right_eq_self (μ := volume) (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ballDensity d ε (x - y) : ℂ)) y]
      simp only [add_sub_cancel_right]
      have hfac : (fun z : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t (z + y) : ℂ)) * (ballDensity d ε z : ℂ)) =
          fun z ↦ Complex.exp ((inner ℝ y t : ℂ) * Complex.I) *
            (Complex.exp (Complex.I * (inner ℝ t z : ℂ)) * (ballDensity d ε z : ℂ)) :=
        funext fun z ↦ by
          rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add, real_inner_comm t y]
          ring_nf
      rw [hfac, integral_const_mul, fourierTransformCW_def]
  simp_rw [hinner]
  rw [integral_mul_const, MeasureTheory.charFun_apply]

end Papers.arxiv_2506_17745
