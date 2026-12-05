module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.Model

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Competing-Curve Characterization and Weighted Arc-Length Estimates

This module formalizes the competing-curve integral characterization and the weighted arc-length
upper and lower estimates from Section 3 of `arXiv:2505.11284` (`main.tex:446–603`):

1. **Competing-curve coordinate and integral characterization**: exact characterization of
   `Papers.«arxiv-2505.11284».IsCompetingCurveFor` in terms of endpoints and the third-coordinate
   integral (`\label{cond-end3}`), its vertically invariant planar reduction, and the specialization
   `∫ s in 0..τ, (deriv w s).2.1 * modelPsi b (w s) = 0` (`\label{eq:endpoint_final}`).
2. **Horizontal speed integrability, coordinate bounds, and square-root perturbation**: working
   directly on `[0, τ]` weighted by `horizSpeed (modelMetric a α) w`, we establish coordinate bounds
   (`\label{eq:w1w2<eps}`), the exact square-root perturbation bound avoiding linearization sign
   issues, and an explicit refutation of the two-sided linear inequality in `main.tex:477`
   (`\label{stima su radice}`).
3. **Weighted arc-length upper and lower estimates**: upper bound (`\label{eq:Jabove-meglio}`) and
   Sussmann-style lower bound (`\label{eq:Jbelow}`) on
   `∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t`.

## Main declarations

- `Papers.«arxiv-2505.11284».isCompetingCurveFor_iff_integral`,
  `Papers.«arxiv-2505.11284».isCompetingCurveFor_iff_integral_of_verticalInvariant`,
  `Papers.«arxiv-2505.11284».integral_deriv_snd_mul_modelPsi_eq_zero`,
  `Papers.«arxiv-2505.11284».integral_deriv_snd_of_modelGamma`.
- `Papers.«arxiv-2505.11284».horizSpeed_modelMetric_eq`,
  `Papers.«arxiv-2505.11284».intervalIntegrable_horizSpeed_modelMetric`,
  `Papers.«arxiv-2505.11284».abs_deriv_fst_le_horizSpeed_modelMetric`,
  `Papers.«arxiv-2505.11284».abs_deriv_snd_le_two_mul_horizSpeed_modelMetric`,
  `Papers.«arxiv-2505.11284».abs_coord_le_of_isCompetingCurveFor_modelGamma`,
  `Papers.«arxiv-2505.11284».abs_deriv_snd_mul_sqrt_modelPhi_sub_one_le`,
  `Papers.«arxiv-2505.11284».not_exists_eps_one_sub_div_three_le_sqrt`.
- `Papers.«arxiv-2505.11284».exists_max_modelPoly_on_Icc`,
  `Papers.«arxiv-2505.11284».modelPsi_eq_sq_prod`,
  `Papers.«arxiv-2505.11284».integral_modelPsi_mul_horizSpeed_le`,
  `Papers.«arxiv-2505.11284».le_integral_modelPsi_mul_horizSpeed`.

## Source correspondence

- `main.tex` Section 3 (`\label{eq:control}`, `\label{cond-end3}`,
  `\label{eq:endpoint_final}`, `\label{stima su radice}`, `\label{eq:w1w2<eps}`,
  `\label{eq:Jabove-meglio}`, `\label{eq:Jbelow}`, `main.tex:446–603`):
  `Papers.«arxiv-2505.11284».isCompetingCurveFor_iff_integral`,
  `Papers.«arxiv-2505.11284».isCompetingCurveFor_iff_integral_of_verticalInvariant`,
  `Papers.«arxiv-2505.11284».integral_deriv_snd_mul_modelPsi_eq_zero`,
  `Papers.«arxiv-2505.11284».abs_coord_le_of_isCompetingCurveFor_modelGamma`,
  `Papers.«arxiv-2505.11284».abs_deriv_snd_mul_sqrt_modelPhi_sub_one_le`,
  `Papers.«arxiv-2505.11284».integral_modelPsi_mul_horizSpeed_le`,
  `Papers.«arxiv-2505.11284».le_integral_modelPsi_mul_horizSpeed`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Competing Curve Integral Characterization -/

section CompetingCurves

private def coord1CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coord2CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def coord3CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]

/-- Composition of `deriv w` with any continuous linear functional `L : ℝ³ →L[ℝ] ℝ` is interval
integrable whenever `w` is absolutely continuous on `[t₁, t₂]`. -/
theorem intervalIntegrable_clm_comp (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {w : ℝ → ℝ × ℝ × ℝ}
    {t₁ t₂ : ℝ} (hw : AbsolutelyContinuousOnInterval w t₁ t₂) :
    IntervalIntegrable (fun t ↦ L (deriv w t)) volume t₁ t₂ := by
  have hint := hw.intervalIntegrable_deriv_of_finiteDimensional
  rw [intervalIntegrable_iff] at hint ⊢; exact L.integrable_comp hint

/-- Fundamental theorem of calculus for `L ∘ w` on `[s₁, s₂] ⊆ uIcc t₁ t₂`. -/
theorem integral_clm_deriv_eq_sub (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {w : ℝ → ℝ × ℝ × ℝ}
    {t₁ t₂ s₁ s₂ : ℝ} (hw : AbsolutelyContinuousOnInterval w t₁ t₂)
    (hs₁ : s₁ ∈ uIcc t₁ t₂) (hs₂ : s₂ ∈ uIcc t₁ t₂) :
    ∫ t in s₁..s₂, L (deriv w t) = L (w s₂) - L (w s₁) := by
  have hsub := hw.mono (uIcc_subset_uIcc hs₁ hs₂)
  rw [L.intervalIntegral_comp_comm hsub.intervalIntegrable_deriv_of_finiteDimensional,
    hsub.integral_deriv_eq_sub_of_finiteDimensional, map_sub]

/-- Interval integrability of the first velocity coordinate `(deriv w t).1`. -/
theorem intervalIntegrable_deriv_fst {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hw : AbsolutelyContinuousOnInterval w t₁ t₂) :
    IntervalIntegrable (fun t ↦ (deriv w t).1) volume t₁ t₂ :=
  intervalIntegrable_clm_comp coord1CLM hw

/-- Interval integrability of the second velocity coordinate `(deriv w t).2.1`. -/
theorem intervalIntegrable_deriv_snd_fst {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hw : AbsolutelyContinuousOnInterval w t₁ t₂) :
    IntervalIntegrable (fun t ↦ (deriv w t).2.1) volume t₁ t₂ :=
  intervalIntegrable_clm_comp coord2CLM hw

/-- Fundamental theorem of calculus for the first coordinate `t ↦ (w t).1`. -/
theorem integral_deriv_fst_eq_sub {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ}
    (hw : AbsolutelyContinuousOnInterval w t₁ t₂)
    (hs₁ : s₁ ∈ uIcc t₁ t₂) (hs₂ : s₂ ∈ uIcc t₁ t₂) :
    ∫ t in s₁..s₂, (deriv w t).1 = (w s₂).1 - (w s₁).1 :=
  integral_clm_deriv_eq_sub coord1CLM hw hs₁ hs₂

/-- Fundamental theorem of calculus for the second coordinate `t ↦ (w t).2.1`. -/
theorem integral_deriv_snd_fst_eq_sub {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ}
    (hw : AbsolutelyContinuousOnInterval w t₁ t₂)
    (hs₁ : s₁ ∈ uIcc t₁ t₂) (hs₂ : s₂ ∈ uIcc t₁ t₂) :
    ∫ t in s₁..s₂, (deriv w t).2.1 = (w s₂).2.1 - (w s₁).2.1 :=
  integral_clm_deriv_eq_sub coord2CLM hw hs₁ hs₂

/-- Coordinate and integral characterization of `IsCompetingCurveFor`: when `ψ` is continuous on
`cylinderOpens Ω`, an absolutely continuous curve `w` on `[0, τ]` valued in `cylinderOpens Ω` with
`w 0 = η T₁` is a competing curve for `η` on `[T₁, T₂]` if and only if its first two endpoint
coordinates match `η T₂` and its third coordinate satisfies
`w₃(t) = η₃(T₁) + ∫₀ᵗ w₂'(s) ψ(w(s)) ds` for all `t ∈ [0, τ]` with terminal integral
`η₃(T₂) - η₃(T₁)`. -/
theorem isCompetingCurveFor_iff_integral {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) {η : ℝ → ℝ × ℝ × ℝ} {T₁ T₂ : ℝ}
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw_mem : ∀ t ∈ Icc 0 τ, w t ∈ cylinderOpens Ω)
    (hw_ac : AbsolutelyContinuousOnInterval w 0 τ) (hw0 : w 0 = η T₁) :
    IsCompetingCurveFor Ω ψ η T₁ T₂ w τ ↔
      (w τ).1 = (η T₂).1 ∧ (w τ).2.1 = (η T₂).2.1 ∧
        (∀ t ∈ Icc 0 τ, (w t).2.2 = (η T₁).2.2 + ∫ s in 0..t, (deriv w s).2.1 * ψ (w s)) ∧
        ∫ s in 0..τ, (deriv w s).2.1 * ψ (w s) = (η T₂).2.2 - (η T₁).2.2 := by
  have huIcc : uIcc (0 : ℝ) τ = Icc 0 τ := uIcc_of_le hτ
  have hψw_cont : ContinuousOn (fun s ↦ ψ (w s)) (uIcc 0 τ) :=
    hψ.comp hw_ac.continuousOn' (fun t ht ↦ hw_mem t (huIcc ▸ ht))
  have hf_int : IntervalIntegrable (fun s ↦ (deriv w s).2.1 * ψ (w s)) volume 0 τ :=
    (intervalIntegrable_clm_comp coord2CLM hw_ac).mul_continuousOn hψw_cont
  rw [isCompetingCurveFor_iff, isHorizontalACCurveOn_iff]; constructor
  · rintro ⟨_, ⟨_, _, _, hderiv⟩, _, hwτ⟩
    have hae : ∀ᵐ s ∂volume.restrict (Icc 0 τ), (deriv w s).2.2 = (deriv w s).2.1 * ψ (w s) :=
      hderiv.mono fun s hs ↦ (mem_frameDistribution_horizFrame_iff ψ (w s) (deriv w s)).mp hs
    have hcoord3 : ∀ t ∈ Icc 0 τ,
        (w t).2.2 = (η T₁).2.2 + ∫ s in 0..t, (deriv w s).2.1 * ψ (w s) := fun t ht ↦ by
      have hint_eq : ∫ s in 0..t, (deriv w s).2.2 = ∫ s in 0..t, (deriv w s).2.1 * ψ (w s) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hae)
      have hftc := integral_clm_deriv_eq_sub coord3CLM hw_ac (huIcc ▸ left_mem_Icc.mpr hτ)
        (huIcc ▸ ht)
      change ∫ s in 0..t, (deriv w s).2.2 = (w t).2.2 - (w 0).2.2 at hftc
      rw [hw0, hint_eq] at hftc; linarith
    exact ⟨congrArg Prod.fst hwτ, congrArg (fun q ↦ q.2.1) hwτ, hcoord3, by
      linarith [hcoord3 τ (right_mem_Icc.mpr hτ), congrArg (fun q ↦ q.2.2) hwτ]⟩
  · rintro ⟨h1, h2, hcoord3, hend⟩
    have h3 : (w τ).2.2 = (η T₂).2.2 := by linarith [hcoord3 τ (right_mem_Icc.mpr hτ)]
    refine ⟨hτ, ⟨hτ, hw_mem, hw_ac, ?_⟩, hw0, by ext <;> assumption⟩
    rcases hτ.eq_or_lt with rfl | _
    · rw [Measure.restrict_eq_zero.mpr (by simp), ae_zero]; exact Filter.eventually_bot
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hw_ac.boundedVariationOn'.ae_differentiableAt_of_mem_uIcc,
        hf_int.ae_hasDerivAt_integral, ae_ne_real 0, ae_ne_real τ] with t hdw hf_der ht0 htτ ht_mem
      have hder3 : HasDerivAt (fun s ↦ (w s).2.2) (deriv w t).2.2 t :=
        coord3CLM.hasFDerivAt.comp_hasDerivAt t (hdw (huIcc ▸ ht_mem)).hasDerivAt
      have hder_int : HasDerivAt (fun s ↦ (η T₁).2.2 + ∫ r in 0..s, (deriv w r).2.1 * ψ (w r))
          ((deriv w t).2.1 * ψ (w t)) t :=
        (hf_der (huIcc ▸ ht_mem) 0 (huIcc ▸ left_mem_Icc.mpr hτ)).const_add (η T₁).2.2
      have heq : (fun s ↦ (w s).2.2) =ᶠ[𝓝 t]
          fun s ↦ (η T₁).2.2 + ∫ r in 0..s, (deriv w r).2.1 * ψ (w r) :=
        eventually_of_mem (Icc_mem_nhds (lt_of_le_of_ne ht_mem.1 (Ne.symm ht0))
          (lt_of_le_of_ne ht_mem.2 htτ)) fun s hs ↦ hcoord3 s hs
      exact (mem_frameDistribution_horizFrame_iff ψ (w t) (deriv w t)).mpr
        (hder3.deriv ▸ hder_int.deriv ▸ heq.deriv_eq)

/-- Planar-coordinate form of `isCompetingCurveFor_iff_integral` when `ψ` is smooth and vertically
invariant (`IsVerticalInvariantOn Ω ψ`, `ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)`). -/
theorem isCompetingCurveFor_iff_integral_of_verticalInvariant {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    (hinv : IsVerticalInvariantOn Ω ψ) {η : ℝ → ℝ × ℝ × ℝ} {T₁ T₂ : ℝ}
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw_mem : ∀ t ∈ Icc 0 τ, w t ∈ cylinderOpens Ω)
    (hw_ac : AbsolutelyContinuousOnInterval w 0 τ) (hw0 : w 0 = η T₁) :
    IsCompetingCurveFor Ω ψ η T₁ T₂ w τ ↔
      (w τ).1 = (η T₂).1 ∧ (w τ).2.1 = (η T₂).2.1 ∧
        (∀ t ∈ Icc 0 τ, (w t).2.2 = (η T₁).2.2 +
          ∫ s in 0..t, (deriv w s).2.1 * ψ ((w s).1, (w s).2.1, 0)) ∧
        ∫ s in 0..τ, (deriv w s).2.1 * ψ ((w s).1, (w s).2.1, 0) =
          (η T₂).2.2 - (η T₁).2.2 := by
  have hint_eq : ∀ t ∈ Icc 0 τ,
      ∫ s in 0..t, (deriv w s).2.1 * ψ ((w s).1, (w s).2.1, 0) =
        ∫ s in 0..t, (deriv w s).2.1 * ψ (w s) := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' : s ∈ Icc 0 τ :=
        (uIcc_of_le ht.1 ▸ hs : s ∈ Icc 0 t) |> fun h ↦ ⟨h.1, h.2.trans ht.2⟩
      rw [hinv.apply_vertical_eq (hψ.differentiableOn (by simp)) (hw_mem s hs') 0]
  rw [isCompetingCurveFor_iff_integral hψ.continuousOn hτ hw_mem hw_ac hw0]
  simp_rw [hint_eq _ (right_mem_Icc.mpr hτ)]
  exact ⟨fun ⟨h1, h2, h3, hend⟩ ↦ ⟨h1, h2, fun t ht ↦ (hint_eq t ht).symm ▸ h3 t ht, hend⟩,
    fun ⟨h1, h2, h3, hend⟩ ↦ ⟨h1, h2, fun t ht ↦ (hint_eq t ht) ▸ h3 t ht, hend⟩⟩

/-- Specialization of the competing-curve integral identity to `modelGamma`: any competing curve
`w` for `modelGamma` on `[T₁, T₂]` satisfies `∫ s in 0..τ, (deriv w s).2.1 * modelPsi b (w s) = 0`.
-/
theorem integral_deriv_snd_mul_modelPsi_eq_zero {b : ℕ} {T₁ T₂ : ℝ} {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma T₁ T₂ w τ) :
    ∫ s in 0..τ, (deriv w s).2.1 * modelPsi b (w s) = 0 := by
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, hw0, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  have hiff := (isCompetingCurveFor_iff_integral
    (contDiff_modelPsi b (n := ∞)).continuous.continuousOn hτ hw_mem hw_ac hw0).mp hcomp
  simpa [modelGamma_apply] using hiff.2.2.2

/-- Total displacement of the second coordinate along any competing curve for `modelGamma` on
`[-ε, ε]` equals `2 * ε`. -/
theorem integral_deriv_snd_of_modelGamma {b : ℕ} {ε : ℝ} {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ) :
    ∫ t in 0..τ, (deriv w t).2.1 = 2 * ε := by
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨_, hhor, hw0, hwτ⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, _, hw_ac, _⟩
  have hftc := integral_deriv_snd_fst_eq_sub hw_ac left_mem_uIcc right_mem_uIcc
  have hw0_2 : (w 0).2.1 = -ε := by simpa [modelGamma_apply] using congrArg (fun q ↦ q.2.1) hw0
  have hwτ_2 : (w τ).2.1 = ε := by simpa [modelGamma_apply] using congrArg (fun q ↦ q.2.1) hwτ
  linarith

end CompetingCurves

/-! ### Section 2: Horizontal Speed Integrability and Pointwise Bounds -/

section SpeedAndPointwiseBounds

/-- Explicit coordinate formula for `horizSpeed (modelMetric a α) w t`. -/
theorem horizSpeed_modelMetric_eq (a : ℕ) (α : ℝ → ℝ) (w : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    horizSpeed (modelMetric a α) w t =
      Real.sqrt ((deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2) := by
  rw [horizSpeed_apply, horizMetricEval_apply, modelMetric_apply]; congr 1; ring

private lemma continuousOn_modelPhi_comp {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hw_mem : ∀ t ∈ Icc t₁ t₂, w t ∈ modelManifoldOpens)
    (hw_ac : AbsolutelyContinuousOnInterval w t₁ t₂) :
    ContinuousOn (fun t ↦ modelPhi a α (w t)) (Icc t₁ t₂) := by
  have hw_cont : ContinuousOn w (Icc t₁ t₂) := by
    simpa only [uIcc_of_le ht] using hw_ac.continuousOn'
  have h1 : ContinuousOn (fun t ↦ (w t).1) (Icc t₁ t₂) := continuous_fst.comp_continuousOn hw_cont
  have h2 : ContinuousOn (fun t ↦ (w t).2.1) (Icc t₁ t₂) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hw_cont
  have hαw : ContinuousOn (fun t ↦ α (w t).2.1) (Icc t₁ t₂) :=
    (isSmoothAlpha_iff.mp hα).1.continuousOn.comp h2 fun t htm ↦
      (mem_modelBaseOpens_iff.mp (mem_cylinderOpens_iff.mp (hw_mem t htm))).2
  simp_rw [modelPhi_apply]; exact continuousOn_const.sub ((hαw.mul h1).mul (h2.pow a))

/-- When `IsSmoothAlpha α`, `horizSpeed (modelMetric a α) w` is interval integrable on `[t₁, t₂]`
for every absolutely continuous curve `w` staying inside `modelManifoldOpens`. -/
theorem intervalIntegrable_horizSpeed_modelMetric {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {w : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hw_mem : ∀ t ∈ Icc t₁ t₂, w t ∈ modelManifoldOpens)
    (hw_ac : AbsolutelyContinuousOnInterval w t₁ t₂) :
    IntervalIntegrable (horizSpeed (modelMetric a α) w) volume t₁ t₂ := by
  have hu₁ := intervalIntegrable_clm_comp coord1CLM hw_ac
  have hu₂ := intervalIntegrable_clm_comp coord2CLM hw_ac
  have hg_int : IntervalIntegrable (fun t ↦ 2 * (|(deriv w t).1| + |(deriv w t).2.1|))
      volume t₁ t₂ :=
    ((hu₁.norm.add hu₂.norm).const_mul 2).congr_ae
      (Eventually.of_forall fun t ↦ by simp [coord1CLM, coord2CLM, Real.norm_eq_abs])
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hu₁ hu₂ hg_int ⊢
  have hφ_am : AEMeasurable (fun t ↦ modelPhi a α (w t)) (volume.restrict (Ioc t₁ t₂)) :=
    ((continuousOn_modelPhi_comp (a := a) hα ht hw_mem hw_ac).mono
      Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hν_asm : AEStronglyMeasurable (horizSpeed (modelMetric a α) w)
      (volume.restrict (Ioc t₁ t₂)) := by
    have hrad : AEMeasurable
        (fun t ↦ Real.sqrt ((deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2))
        (volume.restrict (Ioc t₁ t₂)) :=
      Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hu₁.aestronglyMeasurable.aemeasurable.pow_const 2).add
          (hφ_am.mul (hu₂.aestronglyMeasurable.aemeasurable.pow_const 2)))
    exact (funext (horizSpeed_modelMetric_eq a α w) :
      horizSpeed (modelMetric a α) w = _) ▸ hrad.aestronglyMeasurable
  refine hg_int.mono' hν_asm ?_; rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun t htm ↦ ?_
  obtain ⟨_, hφ_hi⟩ := half_lt_modelPhi_and_lt_three_halves (a := a) hα
    (hw_mem t (Ioc_subset_Icc_self htm))
  have hsq_le : (deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2 ≤
      (2 * (|(deriv w t).1| + |(deriv w t).2.1|)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hφ_hi.le (sq_nonneg (deriv w t).2.1)
    nlinarith [sq_abs (deriv w t).1, sq_abs (deriv w t).2.1,
      abs_nonneg (deriv w t).1, abs_nonneg (deriv w t).2.1]
  rw [Real.norm_of_nonneg (horizSpeed_nonneg _ _ _), horizSpeed_modelMetric_eq]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- Pointwise bound `|(deriv w t).1| ≤ horizSpeed (modelMetric a α) w t` whenever
`w t ∈ modelManifoldOpens` and `IsSmoothAlpha α`. -/
theorem abs_deriv_fst_le_horizSpeed_modelMetric {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {w : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (ht : w t ∈ modelManifoldOpens) :
    |(deriv w t).1| ≤ horizSpeed (modelMetric a α) w t := by
  obtain ⟨hφ_lo, _⟩ := half_lt_modelPhi_and_lt_three_halves (a := a) hα ht
  have hnn : 0 ≤ modelPhi a α (w t) * (deriv w t).2.1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [horizSpeed_modelMetric_eq, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- Pointwise bound `|(deriv w t).2.1| ≤ 2 * horizSpeed (modelMetric a α) w t` whenever
`w t ∈ modelManifoldOpens` and `IsSmoothAlpha α`. -/
theorem abs_deriv_snd_le_two_mul_horizSpeed_modelMetric {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {w : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (ht : w t ∈ modelManifoldOpens) :
    |(deriv w t).2.1| ≤ 2 * horizSpeed (modelMetric a α) w t := by
  obtain ⟨hφ_lo, _⟩ := half_lt_modelPhi_and_lt_three_halves (a := a) hα ht
  have hν_sq : horizSpeed (modelMetric a α) w t ^ 2 =
      (deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2 := by
    rw [horizSpeed_modelMetric_eq,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))]
  have hm : (1 / 2 : ℝ) * (deriv w t).2.1 ^ 2 ≤ modelPhi a α (w t) * (deriv w t).2.1 ^ 2 :=
    mul_le_mul_of_nonneg_right hφ_lo.le (sq_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (deriv w t).1, hν_sq])
    (mul_nonneg (by norm_num) (horizSpeed_nonneg _ _ _)))

/-- Coordinate bound for competing curves: if `w` is a competing curve for `modelGamma` on
`[-ε, ε]` with `0 ≤ ε` and length `L ≤ 2 * ε`, then `|(w t).1| ≤ 2 * ε` and `|(w t).2.1| ≤ 5 * ε`
(in particular `≤ 8 * ε`) for every `t ∈ [0, τ]`. -/
theorem abs_coord_le_of_isCompetingCurveFor_modelGamma {a b : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {ε : ℝ} (hε : 0 ≤ ε) {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |(w t).1| ≤ 2 * ε ∧ |(w t).2.1| ≤ 5 * ε := by
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, hw0, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  have huIcc : uIcc (0 : ℝ) τ = Icc 0 τ := uIcc_of_le hτ
  have hν_int := intervalIntegrable_horizSpeed_modelMetric (a := a) hα hτ hw_mem hw_ac
  have hsub : uIcc 0 t ⊆ uIcc 0 τ := uIcc_subset_uIcc (huIcc ▸ left_mem_Icc.mpr hτ) (huIcc ▸ ht)
  have hν_int_t := hν_int.mono_set hsub
  have hν_le_L : ∫ r in 0..t, horizSpeed (modelMetric a α) w r ≤ 2 * ε := by
    refine le_trans ?_ hL; rw [subRiemannianLengthOn_apply]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun r ↦ horizSpeed_nonneg _ _ _) hν_int
  have hnorm_le : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (g : ℝ → ℝ),
      (∀ r ∈ Icc 0 t, |L (deriv w r)| ≤ g r) → IntervalIntegrable g volume 0 t →
      |L (w t) - L (w 0)| ≤ ∫ r in 0..t, g r := fun L g hg hg_int ↦ by
    rw [← integral_clm_deriv_eq_sub L hw_ac (huIcc ▸ left_mem_Icc.mpr hτ) (huIcc ▸ ht)]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun r ↦ L (deriv w r)) ht.1
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_clm_comp L hw_ac).mono_set hsub).norm hg_int hg)
  have h1 : |(w t).1| ≤ 2 * ε := by
    have hb := hnorm_le coord1CLM (horizSpeed (modelMetric a α) w)
      (fun r hr ↦ abs_deriv_fst_le_horizSpeed_modelMetric hα (hw_mem r ⟨hr.1, hr.2.trans ht.2⟩))
      hν_int_t
    have hw0_1 : (w 0).1 = 0 := by simpa [modelGamma_apply] using congrArg Prod.fst hw0
    change |(w t).1 - (w 0).1| ≤ ∫ r in 0..t, horizSpeed (modelMetric a α) w r at hb
    rw [hw0_1, sub_zero] at hb; exact hb.trans hν_le_L
  have h2 : |(w t).2.1| ≤ 5 * ε := by
    have hb := hnorm_le coord2CLM (fun r ↦ 2 * horizSpeed (modelMetric a α) w r)
      (fun r hr ↦ abs_deriv_snd_le_two_mul_horizSpeed_modelMetric hα
        (hw_mem r ⟨hr.1, hr.2.trans ht.2⟩)) (hν_int_t.const_mul 2)
    have hw0_2 : (w 0).2.1 = -ε := by simpa [modelGamma_apply] using congrArg (fun q ↦ q.2.1) hw0
    change |(w t).2.1 - (w 0).2.1| ≤ ∫ r in 0..t, 2 * horizSpeed (modelMetric a α) w r at hb
    rw [hw0_2, sub_neg_eq_add, intervalIntegral.integral_const_mul] at hb
    have hdiff : |(w t).2.1 + ε| ≤ 4 * ε := by linarith
    calc |(w t).2.1| = |((w t).2.1 + ε) - ε| := by congr 1; ring
      _ ≤ |(w t).2.1 + ε| + |ε| := abs_sub _ _
      _ ≤ 5 * ε := by rw [abs_of_nonneg hε]; linarith
  exact ⟨h1, h2⟩

/-- Counterexample refuting a uniform neighborhood lower bound `1 - t / 3 ≤ √(1 - t)` on
`(-ε₁, ε₁)`: for any `ε₁ > 0`, evaluating at `t = min (ε₁ / 2) (1 / 2) > 0` yields
`√(1 - t) ≤ 1 - t / 2 < 1 - t / 3`. -/
theorem not_exists_eps_one_sub_div_three_le_sqrt :
    ¬ ∃ ε₁ > (0 : ℝ), ∀ t ∈ Ioo (-ε₁) ε₁, 1 - t / 3 ≤ Real.sqrt (1 - t) := by
  rintro ⟨ε₁, hε₁, hbound⟩
  let t : ℝ := min (ε₁ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε₁) (by norm_num)
  have ht_lt : t < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have hle := hbound t ⟨by linarith, ht_lt⟩
  have hsqrt_le : Real.sqrt (1 - t) ≤ 1 - t / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg t]
  linarith

/-- Exact square-root perturbation bound avoiding linearization sign errors: when `IsSmoothAlpha α`,
`w t ∈ modelManifoldOpens`, `|(w t).1| ≤ 8 * ε`, `|(w t).2.1| ≤ 8 * ε`, and `ε ≤ 1 / 65`, we have
`|(deriv w t).2.1| * |√(modelPhi a α (w t)) - 1| ≤`
`|(w t).1 * (w t).2.1 ^ a| * horizSpeed (modelMetric a α) w t`. -/
theorem abs_deriv_snd_mul_sqrt_modelPhi_sub_one_le {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {ε : ℝ} (hε : ε ≤ 1 / 65) {w : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (ht : w t ∈ modelManifoldOpens) (hw1 : |(w t).1| ≤ 8 * ε) (hw2 : |(w t).2.1| ≤ 8 * ε) :
    |(deriv w t).2.1| * |Real.sqrt (modelPhi a α (w t)) - 1| ≤
      |(w t).1 * (w t).2.1 ^ a| * horizSpeed (modelMetric a α) w t := by
  have hx2 := (mem_modelBaseOpens_iff.mp (mem_cylinderOpens_iff.mp ht)).2
  have hα01 := (isSmoothAlpha_iff.mp hα).2 (w t).2.1 hx2
  set s : ℝ := α (w t).2.1 * (w t).1 * (w t).2.1 ^ a
  have hs_abs : |s| ≤ |(w t).1 * (w t).2.1 ^ a| := by
    rw [show s = α (w t).2.1 * ((w t).1 * (w t).2.1 ^ a) by ring, abs_mul, abs_of_nonneg hα01.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hα01.2
  have hs_le : |s| ≤ 8 / 65 := by
    have hpow : |(w t).1| * |(w t).2.1| ^ a ≤ (8 * ε) * 1 :=
      mul_le_mul hw1 (pow_le_one₀ (abs_nonneg _) (by linarith)) (by positivity)
        (by linarith [abs_nonneg (w t).1])
    rw [← abs_pow, ← abs_mul] at hpow; linarith [hs_abs]
  have hφ_gt : (4 / 9 : ℝ) < modelPhi a α (w t) := by
    rw [modelPhi_apply]; linarith [(abs_le.mp hs_le).2]
  have hν_sq : horizSpeed (modelMetric a α) w t ^ 2 =
      (deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2 := by
    rw [horizSpeed_modelMetric_eq,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))]
  have hu₂_le : |(deriv w t).2.1| ≤ (3 / 2 : ℝ) * horizSpeed (modelMetric a α) w t := by
    have hm : (4 / 9 : ℝ) * (deriv w t).2.1 ^ 2 ≤ modelPhi a α (w t) * (deriv w t).2.1 ^ 2 :=
      mul_le_mul_of_nonneg_right hφ_gt.le (sq_nonneg _)
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (deriv w t).1, hν_sq])
      (mul_nonneg (by norm_num) (horizSpeed_nonneg _ _ _)))
  have hsqrt_gt : (2 / 3 : ℝ) < Real.sqrt (modelPhi a α (w t)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hden_pos : 0 < Real.sqrt (modelPhi a α (w t)) + 1 := by linarith
  have hdiff_id : (Real.sqrt (modelPhi a α (w t)) - 1) *
      (Real.sqrt (modelPhi a α (w t)) + 1) = -s := by
    have hsq : Real.sqrt (modelPhi a α (w t)) ^ 2 = modelPhi a α (w t) := Real.sq_sqrt (by linarith)
    have hφ_eq : modelPhi a α (w t) = 1 - s := by rw [modelPhi_apply]
    nlinarith
  have hsqrt_sub : |Real.sqrt (modelPhi a α (w t)) - 1| ≤ (3 / 5 : ℝ) * |s| := by
    have hmul_abs : |Real.sqrt (modelPhi a α (w t)) - 1| *
        (Real.sqrt (modelPhi a α (w t)) + 1) = |s| := by
      rw [← abs_of_pos hden_pos, ← abs_mul, hdiff_id, abs_neg]
    have h53 : (5 / 3 : ℝ) * |Real.sqrt (modelPhi a α (w t)) - 1| ≤
        |Real.sqrt (modelPhi a α (w t)) - 1| * (Real.sqrt (modelPhi a α (w t)) + 1) := by
      nlinarith [abs_nonneg (Real.sqrt (modelPhi a α (w t)) - 1)]
    linarith
  calc |(deriv w t).2.1| * |Real.sqrt (modelPhi a α (w t)) - 1|
      ≤ ((3 / 2 : ℝ) * horizSpeed (modelMetric a α) w t) * ((3 / 5 : ℝ) * |s|) :=
          mul_le_mul hu₂_le hsqrt_sub (abs_nonneg _)
            (mul_nonneg (by norm_num) (horizSpeed_nonneg _ _ _))
    _ ≤ 1 * |(w t).1 * (w t).2.1 ^ a| * horizSpeed (modelMetric a α) w t := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (9 / 10 : ℝ) ≤ 1)
            hs_abs (abs_nonneg _) (by norm_num)) (horizSpeed_nonneg (modelMetric a α) w t)
          linarith
    _ = |(w t).1 * (w t).2.1 ^ a| * horizSpeed (modelMetric a α) w t := by rw [one_mul]

end SpeedAndPointwiseBounds

/-! ### Section 3: Upper and Lower Integral Estimates -/

section IntegralEstimates

/-- Attainment and nonnegativity of `β = sup_{t ∈ [0, τ]} |(w t).1 * (w t).2.1 ^ q|`. -/
theorem exists_max_modelPoly_on_Icc {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw_ac : AbsolutelyContinuousOnInterval w 0 τ) (q : ℕ) :
    let P : ℝ → ℝ := fun t ↦ (w t).1 * (w t).2.1 ^ q
    let β : ℝ := sSup ((fun t ↦ |P t|) '' Icc 0 τ)
    0 ≤ β ∧ (∀ t ∈ Icc 0 τ, |P t| ≤ β) ∧ ∃ t_bar ∈ Icc 0 τ, |P t_bar| = β := by
  intro P β
  have hw_cont : ContinuousOn w (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ] using AbsolutelyContinuousOnInterval.continuousOn' hw_ac
  have hP_cont : ContinuousOn (fun t ↦ |P t|) (Icc 0 τ) :=
    ((continuous_fst.comp_continuousOn hw_cont).mul
      (((continuous_fst.comp continuous_snd).comp_continuousOn hw_cont).pow q)).abs
  obtain ⟨t_bar, ht_bar_mem, ht_bar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hτ⟩ hP_cont
  have hne : ((fun t ↦ |P t|) '' Icc 0 τ).Nonempty := ⟨|P 0|, 0, left_mem_Icc.mpr hτ, rfl⟩
  have hbdd : BddAbove ((fun t ↦ |P t|) '' Icc 0 τ) :=
    ⟨|P t_bar|, by rintro y ⟨t, ht, rfl⟩; exact ht_bar_max ht⟩
  have hβ_eq : β = |P t_bar| :=
    le_antisymm (csSup_le hne fun y ⟨t, ht, hy⟩ ↦ hy ▸ ht_bar_max ht)
      (le_csSup hbdd ⟨t_bar, ht_bar_mem, rfl⟩)
  exact ⟨hβ_eq ▸ abs_nonneg _, fun t ht ↦ hβ_eq ▸ ht_bar_max ht, t_bar, ht_bar_mem, hβ_eq.symm⟩

/-- Algebraic square factorization `modelPsi b x = (x.1 * x.2.1 ^ q) ^ 2` when `b = 2 * q`. -/
theorem modelPsi_eq_sq_prod {b q : ℕ} (hq : b = 2 * q) (x : ℝ × ℝ × ℝ) :
    modelPsi b x = (x.1 * x.2.1 ^ q) ^ 2 := by rw [modelPsi_apply, hq]; ring

private lemma abs_coord_pow_le_beta {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {w : ℝ → ℝ × ℝ × ℝ} {τ ε : ℝ} (hε : ε ≤ 1 / 65)
    (hbd : ∀ t ∈ Icc 0 τ, |(w t).2.1| ≤ 8 * ε) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |(w t).1 * (w t).2.1 ^ a| ≤ |(w t).1 * (w t).2.1 ^ q| := by
  have hqa : q ≤ a := by omega
  rw [abs_mul, abs_pow, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg _) (by linarith [hbd t ht]) hqa) (abs_nonneg _)

private lemma horizSpeed_sub_deriv_snd_mul_sqrt_nonneg {a : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {w : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (ht : w t ∈ modelManifoldOpens) :
    0 ≤ horizSpeed (modelMetric a α) w t - (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) := by
  obtain ⟨hφ_lo, _⟩ := half_lt_modelPhi_and_lt_three_halves (a := a) hα ht
  have hν_sq : horizSpeed (modelMetric a α) w t ^ 2 =
      (deriv w t).1 ^ 2 + modelPhi a α (w t) * (deriv w t).2.1 ^ 2 := by
    rw [horizSpeed_modelMetric_eq,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))]
  have hprod_sq : ((deriv w t).2.1 * Real.sqrt (modelPhi a α (w t))) ^ 2 ≤
      horizSpeed (modelMetric a α) w t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), hν_sq]; linarith [sq_nonneg (deriv w t).1]
  linarith [(abs_le.mp (abs_le.mpr (abs_le_of_sq_le_sq' hprod_sq (horizSpeed_nonneg _ _ _)))).2]

/-- Weighted arc-length upper bound: for `b = 2 * q ≤ 2 * a`, `0 < ε ≤ 1 / 65`, and any competing
curve `w` for `modelGamma|_{[-ε, ε]}` of length `L ≤ 2 * ε`, writing
`β := sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ)`, we have
`∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t ≤`
`β ^ 2 * (L - 2 * ε) + 2 * β ^ 3 * L`. -/
theorem integral_modelPsi_mul_horizSpeed_le {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 65)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε) :
    let L := subRiemannianLengthOn (modelMetric a α) w 0 τ
    let β := sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ)
    ∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t ≤
      β ^ 2 * (L - 2 * ε) + 2 * β ^ 3 * L := by
  intro L β
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, _, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  obtain ⟨hβ_nn, hβ_max, _⟩ := exists_max_modelPoly_on_Icc hτ hw_ac q
  have hcoord : ∀ t ∈ Icc 0 τ, |(w t).1| ≤ 8 * ε ∧ |(w t).2.1| ≤ 8 * ε := fun t ht ↦ by
    have hc := abs_coord_le_of_isCompetingCurveFor_modelGamma hα hε_pos.le hcomp hL ht
    exact ⟨by linarith, by linarith⟩
  have hψ_le : ∀ t ∈ Icc 0 τ, modelPsi b (w t) ≤ β ^ 2 := fun t ht ↦ by
    rw [modelPsi_eq_sq_prod hq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ_max t ht) 2
  have hψ_cont : ContinuousOn (fun t ↦ modelPsi b (w t)) (uIcc 0 τ) :=
    (contDiff_modelPsi b (n := ∞)).continuous.continuousOn.comp hw_ac.continuousOn'
      (mapsTo_univ _ _)
  have hsqrtφ_cont : ContinuousOn (fun t ↦ Real.sqrt (modelPhi a α (w t))) (uIcc 0 τ) :=
    Real.continuous_sqrt.continuousOn.comp
      (by simpa only [uIcc_of_le hτ] using continuousOn_modelPhi_comp (a := a) hα hτ hw_mem hw_ac)
      (mapsTo_univ _ _)
  have hν_int := intervalIntegrable_horizSpeed_modelMetric (a := a) hα hτ hw_mem hw_ac
  have hu₂_int := intervalIntegrable_deriv_snd_fst hw_ac
  have hu₂φ_int := hu₂_int.mul_continuousOn hsqrtφ_cont
  have hu₂ψ_int := hu₂_int.mul_continuousOn hψ_cont
  have hu₂φψ_int := hu₂φ_int.mul_continuousOn hψ_cont
  have hdiff_int := hν_int.sub hu₂φ_int
  have hsplit : ∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t =
      (∫ t in 0..τ, modelPsi b (w t) * (horizSpeed (modelMetric a α) w t -
        (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)))) +
      (∫ t in 0..τ, (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) * modelPsi b (w t)) := by
    rw [← intervalIntegral.integral_add (hdiff_int.continuousOn_mul hψ_cont) hu₂φψ_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpert_le : ∀ t ∈ Icc 0 τ,
      |(deriv w t).2.1| * |Real.sqrt (modelPhi a α (w t)) - 1| ≤
        β * horizSpeed (modelMetric a α) w t := fun t ht ↦
    (abs_deriv_snd_mul_sqrt_modelPhi_sub_one_le hα hε_le (hw_mem t ht)
      (hcoord t ht).1 (hcoord t ht).2).trans
      (mul_le_mul_of_nonneg_right
        ((abs_coord_pow_le_beta hq hb_le hε_le (fun r hr ↦ (hcoord r hr).2) ht).trans
          (hβ_max t ht)) (horizSpeed_nonneg _ _ _))
  have hu₂_sub_int : IntervalIntegrable
      (fun t ↦ (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1)) volume 0 τ :=
    hu₂_int.mul_continuousOn (hsqrtφ_cont.sub (continuousOn_const (c := (1 : ℝ))))
  have hpert_int :
      -∫ t in 0..τ, (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1) ≤ β * L := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun t ↦ (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1)) hτ
    simp only [Real.norm_eq_abs] at hnorm
    have hmono := intervalIntegral.integral_mono_on hτ hu₂_sub_int.norm (hν_int.const_mul β)
      fun t ht ↦ by rw [Real.norm_eq_abs, abs_mul]; exact hpert_le t ht
    rw [intervalIntegral.integral_const_mul, ← subRiemannianLengthOn_apply] at hmono
    exact (neg_le_abs _).trans (hnorm.trans hmono)
  have hterm1_le : ∫ t in 0..τ, modelPsi b (w t) * (horizSpeed (modelMetric a α) w t -
        (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t))) ≤ β ^ 2 * (L - 2 * ε + β * L) := by
    have hmono1 := intervalIntegral.integral_mono_on hτ (hdiff_int.continuousOn_mul hψ_cont)
      (hdiff_int.const_mul (β ^ 2)) fun t ht ↦ mul_le_mul_of_nonneg_right (hψ_le t ht)
        (horizSpeed_sub_deriv_snd_mul_sqrt_nonneg hα (hw_mem t ht))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hν_int hu₂φ_int,
      ← subRiemannianLengthOn_apply] at hmono1
    have hid : ∫ t in 0..τ, (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) =
        (∫ t in 0..τ, (deriv w t).2.1) +
          ∫ t in 0..τ, (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1) := by
      rw [← intervalIntegral.integral_add hu₂_int hu₂_sub_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hu₂_eq := integral_deriv_snd_of_modelGamma hcomp
    exact hmono1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β))
  have hterm2_le : ∫ t in 0..τ, (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) *
      modelPsi b (w t) ≤ β ^ 3 * L := by
    have hzero := integral_deriv_snd_mul_modelPsi_eq_zero hcomp
    have hsub_eq :
        (∫ t in 0..τ, (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) * modelPsi b (w t)) -
        (∫ t in 0..τ, (deriv w t).2.1 * modelPsi b (w t)) =
        ∫ t in 0..τ, (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1) * modelPsi b (w t) := by
      rw [← intervalIntegral.integral_sub hu₂φψ_int hu₂ψ_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hid : ∫ t in 0..τ, (deriv w t).2.1 * Real.sqrt (modelPhi a α (w t)) * modelPsi b (w t) =
        ∫ t in 0..τ,
          (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1) * modelPsi b (w t) := by linarith
    rw [hid]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t ↦ (deriv w t).2.1 * (Real.sqrt (modelPhi a α (w t)) - 1) * modelPsi b (w t)) hτ
    simp only [Real.norm_eq_abs] at hnorm
    refine (le_abs_self _).trans (hnorm.trans ?_)
    refine (intervalIntegral.integral_mono_on hτ (hu₂_sub_int.mul_continuousOn hψ_cont).norm
      ((hν_int.const_mul β).mul_const (β ^ 2)) fun t ht ↦ ?_).trans_eq ?_
    · have hψ_nn : 0 ≤ modelPsi b (w t) := by rw [modelPsi_eq_sq_prod hq]; exact sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hψ_nn]
      exact mul_le_mul (hpert_le t ht) (hψ_le t ht) hψ_nn
        (mul_nonneg hβ_nn (horizSpeed_nonneg _ _ _))
    · have hrew : (fun t ↦ (β * horizSpeed (modelMetric a α) w t) * β ^ 2) =
          fun t ↦ β ^ 3 * horizSpeed (modelMetric a α) w t := funext fun t ↦ by ring
      rw [hrew, intervalIntegral.integral_const_mul, ← subRiemannianLengthOn_apply]
  linarith [hsplit, hterm1_le, hterm2_le]

private lemma abs_deriv_P_le_horizSpeed {a b q : ℕ} (hq : b = 2 * q) {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε) :
    let P : ℝ → ℝ := fun t ↦ (w t).1 * (w t).2.1 ^ q
    ∀ᵐ t, t ∈ uIcc 0 τ → |deriv P t| ≤ horizSpeed (modelMetric a α) w t := by
  intro P
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, _, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  filter_upwards [hw_ac.boundedVariationOn'.ae_differentiableAt_of_mem_uIcc] with t hdw htm
  have ht_icc : t ∈ Icc 0 τ := uIcc_of_le hτ ▸ htm
  have hd_w := (hdw htm).hasDerivAt
  have hd1 : HasDerivAt (fun r ↦ (w r).1) (deriv w t).1 t :=
    coord1CLM.hasFDerivAt.comp_hasDerivAt t hd_w
  have hd2 : HasDerivAt (fun r ↦ (w r).2.1) (deriv w t).2.1 t :=
    coord2CLM.hasFDerivAt.comp_hasDerivAt t hd_w
  have hu₁_le := abs_deriv_fst_le_horizSpeed_modelMetric (a := a) hα (hw_mem t ht_icc)
  have hu₂_le := abs_deriv_snd_le_two_mul_horizSpeed_modelMetric (a := a) hα (hw_mem t ht_icc)
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact (by simpa [P] using hd1 : HasDerivAt P (deriv w t).1 t).deriv ▸ hu₁_le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
    have hd2_pow : HasDerivAt (fun r ↦ (w r).2.1 ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (w t).2.1 ^ k * (deriv w t).2.1) t := by
      simpa using HasDerivAt.fun_pow hd2 (k + 1)
    have hdP : HasDerivAt P ((deriv w t).1 * (w t).2.1 ^ (k + 1) +
        (w t).1 * (((k + 1 : ℕ) : ℝ) * (w t).2.1 ^ k * (deriv w t).2.1)) t :=
      hd1.fun_mul hd2_pow
    have hc := abs_coord_le_of_isCompetingCurveFor_modelGamma hα hε_pos.le hcomp hL ht_icc
    have hq_bd' : (2 + (b : ℝ)) * (8 * ε) ^ (k + 1) ≤ 1 :=
      hq_bd.resolve_left (Nat.succ_ne_zero k)
    have hb_cast : (b : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    rw [hdP.deriv]
    calc |(deriv w t).1 * (w t).2.1 ^ (k + 1) +
            (w t).1 * (((k + 1 : ℕ) : ℝ) * (w t).2.1 ^ k * (deriv w t).2.1)|
        ≤ |(deriv w t).1| * |(w t).2.1| ^ (k + 1) +
            |(w t).1| * (((k + 1 : ℕ) : ℝ) * |(w t).2.1| ^ k * |(deriv w t).2.1|) := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ horizSpeed (modelMetric a α) w t * (8 * ε) ^ (k + 1) + (8 * ε) *
            (((k + 1 : ℕ) : ℝ) * (8 * ε) ^ k * (2 * horizSpeed (modelMetric a α) w t)) :=
            add_le_add (mul_le_mul hu₁_le (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
              (by positivity) (horizSpeed_nonneg _ _ _))
              (mul_le_mul (by linarith) (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (Nat.cast_nonneg _))
                hu₂_le (abs_nonneg _) (by positivity)) (by positivity) (by linarith))
      _ = (1 + 2 * ((k + 1 : ℕ) : ℝ)) * (8 * ε) ^ (k + 1) * horizSpeed (modelMetric a α) w t := by
            rw [pow_succ']; ring
      _ ≤ (2 + (b : ℝ)) * (8 * ε) ^ (k + 1) * horizSpeed (modelMetric a α) w t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _))
              (horizSpeed_nonneg _ _ _)
      _ ≤ horizSpeed (modelMetric a α) w t := by
            simpa using mul_le_mul_of_nonneg_right hq_bd' (horizSpeed_nonneg (modelMetric a α) w t)

/-- Sussmann-style weighted arc-length lower bound: under `b = 2 * q`, `0 < ε`,
`q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1`, and `L ≤ 2 * ε`, we have
`β ^ 3 / 8 ≤ ∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t`. -/
theorem le_integral_modelPsi_mul_horizSpeed {a b q : ℕ} (hq : b = 2 * q)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε) :
    let β := sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ)
    β ^ 3 / 8 ≤ ∫ t in 0..τ, modelPsi b (w t) * horizSpeed (modelMetric a α) w t := by
  intro β
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, hw0, hwτ⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  obtain ⟨hβ_nn, _, t_bar, ht_bar_mem, ht_bar_eq⟩ := exists_max_modelPoly_on_Icc hτ hw_ac q
  let ν : ℝ → ℝ := horizSpeed (modelMetric a α) w
  have hν_int := intervalIntegrable_horizSpeed_modelMetric (a := a) hα hτ hw_mem hw_ac
  have hψ_cont : ContinuousOn (fun t ↦ modelPsi b (w t)) (uIcc 0 τ) :=
    (contDiff_modelPsi b (n := ∞)).continuous.continuousOn.comp hw_ac.continuousOn'
      (mapsTo_univ _ _)
  have hJ_int : IntervalIntegrable (fun t ↦ modelPsi b (w t) * ν t) volume 0 τ :=
    hν_int.continuousOn_mul hψ_cont
  have hJ_nn : 0 ≤ ∫ t in 0..τ, modelPsi b (w t) * ν t :=
    intervalIntegral.integral_nonneg hτ fun t _ ↦
      mul_nonneg (by rw [modelPsi_eq_sq_prod hq]; exact sq_nonneg _) (horizSpeed_nonneg _ _ _)
  rcases hβ_nn.eq_or_lt with hβ0 | _
  · dsimp only [β]; rw [← hβ0, zero_pow (by norm_num), zero_div]; exact hJ_nn
  let P : ℝ → ℝ := fun t ↦ (w t).1 * (w t).2.1 ^ q
  let S : ℝ → ℝ := fun t ↦ ∫ r in 0..t, ν r
  have hP_ac : AbsolutelyContinuousOnInterval P 0 τ := by
    have hpow : ∀ k : ℕ, AbsolutelyContinuousOnInterval (fun t ↦ (w t).2.1 ^ k) 0 τ := fun k ↦ by
      induction k with
      | zero =>
          simpa using (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      | succ k ih =>
          exact ((coord2CLM.lipschitzWith.comp_absolutelyContinuousOnInterval hw_ac).mul ih).congr
            fun t _ ↦ (pow_succ' _ k).symm
    exact (coord1CLM.lipschitzWith.comp_absolutelyContinuousOnInterval hw_ac).mul (hpow q)
  have hderiv_P := abs_deriv_P_le_horizSpeed hq hα hε_pos hq_bd hcomp hL
  have hS_sub_eq : ∀ t₁ ∈ Icc 0 τ, ∀ t₂ ∈ Icc 0 τ, S t₂ - S t₁ = ∫ r in t₁..t₂, ν r := by
    intro t₁ ht₁ t₂ ht₂; have h0 := uIcc_of_le hτ ▸ left_mem_Icc.mpr hτ
    exact intervalIntegral.integral_interval_sub_left
      (hν_int.mono_set (uIcc_subset_uIcc h0 (uIcc_of_le hτ ▸ ht₂)))
      (hν_int.mono_set (uIcc_subset_uIcc h0 (uIcc_of_le hτ ▸ ht₁)))
  have hP_lip_S : ∀ t₁ ∈ Icc 0 τ, ∀ t₂ ∈ Icc 0 τ, t₁ ≤ t₂ → |P t₂ - P t₁| ≤ S t₂ - S t₁ := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hsub_icc : uIcc t₁ t₂ ⊆ uIcc 0 τ :=
      uIcc_subset_uIcc (uIcc_of_le hτ ▸ ht₁) (uIcc_of_le hτ ▸ ht₂)
    have hP_sub := hP_ac.mono hsub_icc
    have hmono : ∫ r in t₁..t₂, |deriv P r| ≤ ∫ r in t₁..t₂, ν r := by
      refine intervalIntegral.integral_mono_ae_restrict hle hP_sub.intervalIntegrable_deriv.norm
        (hν_int.mono_set hsub_icc) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hderiv_P] with r hr hrm; exact hr (hsub_icc (uIcc_of_le hle ▸ hrm))
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv P) hle
    simp only [Real.norm_eq_abs, hP_sub.integral_deriv_eq_sub] at hnorm
    linarith [hS_sub_eq t₁ ht₁ t₂ ht₂]
  have hS_mono : MonotoneOn S (Icc 0 τ) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
    have hsub_s := hS_sub_eq t₁ ht₁ t₂ ht₂
    have hnn : 0 ≤ ∫ r in t₁..t₂, ν r :=
      intervalIntegral.integral_nonneg hle fun r _ ↦ horizSpeed_nonneg _ w r
    linarith
  have hS_cont : ContinuousOn S (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ] using
      (hν_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hP0 : P 0 = 0 := by
    simp [P, show (w 0).1 = 0 by simpa [modelGamma_apply] using congrArg Prod.fst hw0]
  have hPτ : P τ = 0 := by
    simp [P, show (w τ).1 = 0 by simpa [modelGamma_apply] using congrArg Prod.fst hwτ]
  have hS0 : S 0 = 0 := by simp [S]
  have hβ_le_S : β ≤ S t_bar := by
    have h1 := hP_lip_S 0 (left_mem_Icc.mpr hτ) t_bar ht_bar_mem ht_bar_mem.1
    rw [hP0, sub_zero, ht_bar_eq, hS0, sub_zero] at h1; exact h1
  have hS_add_β : S t_bar + β ≤ S τ := by
    have h1 := hP_lip_S t_bar ht_bar_mem τ (right_mem_Icc.mpr hτ) ht_bar_mem.2
    rw [hPτ, zero_sub, abs_neg, ht_bar_eq] at h1; linarith
  obtain ⟨t_lo, ht_lo_mem, ht_lo_eq⟩ := intermediate_value_Icc ht_bar_mem.1
    (hS_cont.mono (Icc_subset_Icc_right ht_bar_mem.2))
    (show S t_bar - β / 2 ∈ Icc (S 0) (S t_bar) from ⟨by linarith [hβ_le_S, hS0], by linarith⟩)
  obtain ⟨t_hi, ht_hi_mem, ht_hi_eq⟩ := intermediate_value_Icc ht_bar_mem.2
    (hS_cont.mono (Icc_subset_Icc_left ht_bar_mem.1))
    (show S t_bar + β / 2 ∈ Icc (S t_bar) (S τ) from ⟨by linarith, by linarith [hS_add_β]⟩)
  have ht_lo_icc : t_lo ∈ Icc 0 τ := ⟨ht_lo_mem.1, ht_lo_mem.2.trans ht_bar_mem.2⟩
  have ht_hi_icc : t_hi ∈ Icc 0 τ := ⟨ht_bar_mem.1.trans ht_hi_mem.1, ht_hi_mem.2⟩
  have hlo_hi : t_lo ≤ t_hi := ht_lo_mem.2.trans ht_hi_mem.1
  have hψ_lower : ∀ t ∈ Icc t_lo t_hi, β ^ 2 / 4 ≤ modelPsi b (w t) := fun t ht ↦ by
    have ht_icc : t ∈ Icc 0 τ := ⟨ht_lo_icc.1.trans ht.1, ht.2.trans ht_hi_icc.2⟩
    have hS_diff : |S t - S t_bar| ≤ β / 2 := abs_sub_le_iff.mpr
      ⟨by linarith [hS_mono ht_icc ht_hi_icc ht.2, ht_hi_eq],
       by linarith [hS_mono ht_lo_icc ht_icc ht.1, ht_lo_eq]⟩
    have hP_diff : |P t_bar - P t| ≤ β / 2 := by
      rcases le_total t t_bar with htb | hbt
      · have h := hP_lip_S t ht_icc t_bar ht_bar_mem htb
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hS_mono ht_icc ht_bar_mem htb))] at hS_diff
        linarith
      · have h := hP_lip_S t_bar ht_bar_mem t ht_icc hbt
        rw [abs_of_nonneg (sub_nonneg.mpr (hS_mono ht_bar_mem ht_icc hbt))] at hS_diff
        rw [abs_sub_comm] at h; linarith
    have hP_lb : β / 2 ≤ |P t| := by linarith [abs_sub_abs_le_abs_sub (P t_bar) (P t), ht_bar_eq]
    rw [modelPsi_eq_sq_prod hq, ← sq_abs (P t)]; linarith [pow_le_pow_left₀ (by linarith) hP_lb 2]
  have hJ_sub : (∫ t in t_lo..t_hi, modelPsi b (w t) * ν t) ≤ ∫ t in 0..τ, modelPsi b (w t) * ν t :=
    intervalIntegral.integral_mono_interval ht_lo_icc.1 hlo_hi ht_hi_icc.2
      (Eventually.of_forall fun t ↦ mul_nonneg (by rw [modelPsi_eq_sq_prod hq]; exact sq_nonneg _)
        (horizSpeed_nonneg _ _ _)) hJ_int
  have hJ_mid : β ^ 3 / 4 ≤ ∫ t in t_lo..t_hi, modelPsi b (w t) * ν t := by
    have hsub_uIcc : uIcc t_lo t_hi ⊆ uIcc 0 τ :=
      uIcc_subset_uIcc (uIcc_of_le hτ ▸ ht_lo_icc) (uIcc_of_le hτ ▸ ht_hi_icc)
    have hmono := intervalIntegral.integral_mono_on hlo_hi
      ((hν_int.mono_set hsub_uIcc).const_mul (β ^ 2 / 4)) (hJ_int.mono_set hsub_uIcc)
      fun t ht ↦ mul_le_mul_of_nonneg_right (hψ_lower t ht) (horizSpeed_nonneg _ _ _)
    rw [intervalIntegral.integral_const_mul, ← hS_sub_eq t_lo ht_lo_icc t_hi ht_hi_icc,
      ht_hi_eq, ht_lo_eq] at hmono; linarith
  linarith [pow_nonneg hβ_nn 3, hJ_mid, hJ_sub]

end IntegralEstimates

end Papers.arxiv_2505_11284
