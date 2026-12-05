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

public import Papers.arxiv_2505_11284.MinimalityEstimates

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Length-Minimizing Property and Geodesicity of Degenerate Abnormal Curves

This module completes Section 3 and proves **Theorem 1.1**
(`\label{thm:esempio-dipendenza-metrica}`, `main.tex:104–108, 604–610`) of `arXiv:2505.11284`:
for `Even b` with `b ≤ 2 * a`, there exists `ε ∈ (0, 1)` (independent of `α`) such that for every
admissible metric coefficient `α ∈ C^∞((-1, 1), [0, 1])`, the abnormal line `γ(t) = (0, t, 0)`
restricted to `[-ε, ε]` is a sub-Riemannian geodesic in `(M, 𝒟_b, g_{a,α})`:

1. **Length lower bound and reparametrization rigidity**: combining the upper and lower weighted
   arc-length estimates from `Papers.«arxiv-2505.11284».MinimalityEstimates` forces `β = 0` and
   `2 * ε ≤ L(w)` for every competing horizontal AC curve, with exact monotone reparametrization
   rigidity when `L(w) ≤ 2 * ε`.
2. **Geodesicity and Theorem 1.1**: concatenation on `[-ε, ε]` together with
   `Papers.«arxiv-2505.11284».subRiemannianEDist_symm` yields
   `d_e(γ(s), γ(t)) = ENNReal.ofReal |s - t|` on `[-ε, ε]`, establishing
   `Papers.«arxiv-2505.11284».exists_eps_isSubRiemannianGeodesicOn_modelGamma` and the real-valued
   distance corollary `Papers.«arxiv-2505.11284».subRiemannianDist_modelGamma_eq_abs`.

## Main declarations

- `Papers.«arxiv-2505.11284».two_mul_eps_le_subRiemannianLengthOn_of_isCompetingCurveFor`,
  `Papers.«arxiv-2505.11284».isReparam_modelGamma_of_subRiemannianLengthOn_eq`.
- `Papers.«arxiv-2505.11284».subRiemannianEDist_modelGamma_le`,
  `Papers.«arxiv-2505.11284».subRiemannianEDist_modelGamma_eq_ofReal_abs`,
  `Papers.«arxiv-2505.11284».isSubRiemannianGeodesicOn_modelGamma`,
  `Papers.«arxiv-2505.11284».isLengthMinimizerOn_modelGamma`,
  `Papers.«arxiv-2505.11284».exists_eps_isSubRiemannianGeodesicOn_modelGamma`,
  `Papers.«arxiv-2505.11284».subRiemannianDist_modelGamma_eq_abs`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{thm:esempio-dipendenza-metrica}`, `main.tex:104–108`):
    `Papers.«arxiv-2505.11284».exists_eps_isSubRiemannianGeodesicOn_modelGamma`,
    `Papers.«arxiv-2505.11284».subRiemannianDist_modelGamma_eq_abs`.
  - Section 3 (`main.tex:470, 604–610`):
    `Papers.«arxiv-2505.11284».two_mul_eps_le_subRiemannianLengthOn_of_isCompetingCurveFor`,
    `Papers.«arxiv-2505.11284».isReparam_modelGamma_of_subRiemannianLengthOn_eq`,
    `Papers.«arxiv-2505.11284».isSubRiemannianGeodesicOn_modelGamma`,
    `Papers.«arxiv-2505.11284».isLengthMinimizerOn_modelGamma`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Length Lower Bound and Reparametrization Rigidity -/

section LengthLowerBoundAndRigidity

private lemma beta_eq_zero_of_isCompetingCurveFor {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 65)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε) :
    sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ) = 0 := by
  set β := sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ)
  set L := subRiemannianLengthOn (modelMetric a α) w 0 τ
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, _, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, _, hw_ac, _⟩
  obtain ⟨hβ_nn, _, _⟩ := exists_max_modelPoly_on_Icc hτ hw_ac q
  have hup := integral_modelPsi_mul_horizSpeed_le hq hb_le hα hε_pos hε_le hcomp hL
  have hlo := le_integral_modelPsi_mul_horizSpeed hq hα hε_pos hq_bd hcomp hL
  dsimp only at hup hlo
  have hneg : β ^ 2 * (L - 2 * ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) (by linarith)
  have hfac : β ^ 3 * (1 / 8 - 2 * L) ≤ 0 := by linarith [hlo.trans hup]
  have hβ_cube : β ^ 3 ≤ 0 := nonpos_of_mul_nonpos_left hfac (by linarith)
  exact eq_zero_of_pow_eq_zero (le_antisymm hβ_cube (pow_nonneg hβ_nn 3))

private lemma modelPhi_eq_one_of_beta_eq_zero {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    (α : ℝ → ℝ) {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw_ac : AbsolutelyContinuousOnInterval w 0 τ)
    (hβ0 : sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    modelPhi a α (w t) = 1 := by
  obtain ⟨_, hβ_max, _⟩ := exists_max_modelPoly_on_Icc hτ hw_ac q
  have hPt : (w t).1 * (w t).2.1 ^ q = 0 := abs_nonpos_iff.mp (hβ0 ▸ hβ_max t ht)
  rw [modelPhi_apply]
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp only [pow_zero, mul_one] at hPt; rw [hPt, mul_zero, zero_mul, sub_zero]
  · have ha_pos : 0 < a := by omega
    rcases mul_eq_zero.mp hPt with h1 | h2
    · rw [h1, mul_zero, zero_mul, sub_zero]
    · rw [eq_zero_of_pow_eq_zero h2, zero_pow ha_pos.ne', mul_zero, sub_zero]

private lemma deriv_snd_le_horizSpeed_of_beta_eq_zero {a b q : ℕ} (hq : b = 2 * q)
    (hb_le : b ≤ 2 * a) (α : ℝ → ℝ) {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw_ac : AbsolutelyContinuousOnInterval w 0 τ)
    (hβ0 : sSup ((fun t ↦ |(w t).1 * (w t).2.1 ^ q|) '' Icc 0 τ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (deriv w t).2.1 ≤ horizSpeed (modelMetric a α) w t := by
  have hφ1 := modelPhi_eq_one_of_beta_eq_zero (a := a) hq hb_le α hτ hw_ac hβ0 ht
  rw [horizSpeed_modelMetric_eq, hφ1, one_mul]
  have hle : (deriv w t).2.1 ≤ Real.sqrt ((deriv w t).2.1 ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  exact hle.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv w t).1]))

/-- Universal length lower bound: if `b = 2 * q ≤ 2 * a`, `IsSmoothAlpha α`, `0 < ε ≤ 1 / 65`,
and `q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1`, then every competing horizontal AC curve `w` for
`modelGamma|_{[-ε, ε]}` has `2 * ε ≤ subRiemannianLengthOn (modelMetric a α) w 0 τ`. -/
theorem two_mul_eps_le_subRiemannianLengthOn_of_isCompetingCurveFor {a b q : ℕ} (hq : b = 2 * q)
    (hb_le : b ≤ 2 * a) {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 65) (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ) :
    2 * ε ≤ subRiemannianLengthOn (modelMetric a α) w 0 τ := by
  by_contra! hL_lt
  have hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε := hL_lt.le
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, _, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  have hβ0 := beta_eq_zero_of_isCompetingCurveFor hq hb_le hα hε_pos hε_le hq_bd hcomp hL
  have hmono := intervalIntegral.integral_mono_on hτ (intervalIntegrable_deriv_snd_fst hw_ac)
    (intervalIntegrable_horizSpeed_modelMetric (a := a) hα hτ hw_mem hw_ac)
    fun t ht ↦ deriv_snd_le_horizSpeed_of_beta_eq_zero (a := a) hq hb_le α hτ hw_ac hβ0 ht
  rw [integral_deriv_snd_of_modelGamma hcomp, ← subRiemannianLengthOn_apply] at hmono
  linarith

/-- Monotone reparametrization rigidity: if a competing horizontal AC curve `w` for
`modelGamma|_{[-ε, ε]}` achieves `subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε`, then
`w t = modelGamma (w t).2.1` for all `t ∈ [0, τ]` and `t ↦ (w t).2.1` is monotone on `[0, τ]`. -/
theorem isReparam_modelGamma_of_subRiemannianLengthOn_eq {a b q : ℕ} (hq : b = 2 * q)
    (hb_le : b ≤ 2 * a) {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 65) (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {w : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}
    (hcomp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε w τ)
    (hL : subRiemannianLengthOn (modelMetric a α) w 0 τ ≤ 2 * ε) :
    (∀ t ∈ Icc 0 τ, w t = modelGamma (w t).2.1) ∧ MonotoneOn (fun t ↦ (w t).2.1) (Icc 0 τ) := by
  rcases isCompetingCurveFor_iff.mp hcomp with ⟨hτ, hhor, hw0, _⟩
  rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hw_mem, hw_ac, _⟩
  have hβ0 := beta_eq_zero_of_isCompetingCurveFor hq hb_le hα hε_pos hε_le hq_bd hcomp hL
  have hL_eq : subRiemannianLengthOn (modelMetric a α) w 0 τ = 2 * ε :=
    le_antisymm hL (two_mul_eps_le_subRiemannianLengthOn_of_isCompetingCurveFor hq hb_le hα
      hε_pos hε_le hq_bd hcomp)
  have hu₂_int := intervalIntegrable_deriv_snd_fst hw_ac
  have hν_int := intervalIntegrable_horizSpeed_modelMetric (a := a) hα hτ hw_mem hw_ac
  have hdiff_zero : ∫ t in 0..τ, (horizSpeed (modelMetric a α) w t - (deriv w t).2.1) = 0 := by
    rw [intervalIntegral.integral_sub hν_int hu₂_int, ← subRiemannianLengthOn_apply, hL_eq,
      integral_deriv_snd_of_modelGamma hcomp, sub_self]
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 τ)]
      (fun t ↦ horizSpeed (modelMetric a α) w t - (deriv w t).2.1) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ sub_nonneg.mpr
      (deriv_snd_le_horizSpeed_of_beta_eq_zero (a := a) hq hb_le α hτ hw_ac hβ0
        (Ioc_subset_Icc_self ht))
  have hae_diff0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hτ hae_nn
    (hν_int.sub hu₂_int)).mp hdiff_zero
  have hae_icc : ∀ᵐ t ∂volume.restrict (Icc 0 τ), (deriv w t).1 = 0 ∧ 0 ≤ (deriv w t).2.1 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae_diff0, ae_restrict_mem measurableSet_Ioc] with t ht htm
    have hsub0 : horizSpeed (modelMetric a α) w t - (deriv w t).2.1 = 0 := ht
    have hφ1 := modelPhi_eq_one_of_beta_eq_zero (a := a) hq hb_le α hτ hw_ac hβ0
      (Ioc_subset_Icc_self htm)
    have hν_eq : Real.sqrt ((deriv w t).1 ^ 2 + (deriv w t).2.1 ^ 2) = (deriv w t).2.1 := by
      rw [← one_mul ((deriv w t).2.1 ^ 2), ← hφ1, ← horizSpeed_modelMetric_eq]; linarith
    have hsq : (deriv w t).1 ^ 2 + (deriv w t).2.1 ^ 2 = (deriv w t).2.1 ^ 2 := by
      calc
        (deriv w t).1 ^ 2 + (deriv w t).2.1 ^ 2
          = Real.sqrt ((deriv w t).1 ^ 2 + (deriv w t).2.1 ^ 2) ^ 2 :=
              (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
        _ = (deriv w t).2.1 ^ 2 := by rw [hν_eq]
    exact ⟨sq_eq_zero_iff.mp (by linarith), hν_eq ▸ Real.sqrt_nonneg _⟩
  have hw1_zero : ∀ t ∈ Icc 0 τ, (w t).1 = 0 := by
    intro t ht
    have hae1 : (fun r ↦ (deriv w r).1) =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
      (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hae_icc).mono fun _ h ↦ h.1
    have hint0 : ∫ r in 0..t, (deriv w r).1 = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_congr_ae hae1]; simp
    have hftc := integral_deriv_fst_eq_sub hw_ac (uIcc_of_le hτ ▸ left_mem_Icc.mpr hτ)
      (uIcc_of_le hτ ▸ ht)
    have hw0_1 : (w 0).1 = 0 := by simpa [modelGamma_apply] using congrArg Prod.fst hw0
    linarith
  have hcomp_iff := (isCompetingCurveFor_iff_integral
    (contDiff_modelPsi b (n := ∞)).continuous.continuousOn hτ hw_mem hw_ac hw0).mp hcomp
  have hw3_zero : ∀ t ∈ Icc 0 τ, (w t).2.2 = 0 := by
    intro t ht
    have hint0 : ∫ s in 0..t, (deriv w s).2.1 * modelPsi b (w s) =
        ∫ _ in 0..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_icc : s ∈ Icc 0 τ :=
        (uIcc_of_le ht.1 ▸ hs : s ∈ Icc 0 t) |> fun h ↦ ⟨h.1, h.2.trans ht.2⟩
      rw [modelPsi_apply, hw1_zero s hs_icc]; simp
    rw [intervalIntegral.integral_zero] at hint0
    have hw0_3 : (modelGamma (-ε)).2.2 = 0 := by simp [modelGamma_apply]
    linarith [hcomp_iff.2.2.1 t ht]
  refine ⟨fun t ht ↦ by rw [modelGamma_apply]; ext <;> simp [hw1_zero t ht, hw3_zero t ht],
    fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
  have hftc := integral_deriv_snd_fst_eq_sub hw_ac (uIcc_of_le hτ ▸ ht₁) (uIcc_of_le hτ ▸ ht₂)
  have hae2 : 0 ≤ᵐ[volume.restrict (Icc t₁ t₂)] fun r ↦ (deriv w r).2.1 :=
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₁.1 ht₂.2) hae_icc).mono
      fun _ h ↦ h.2
  linarith [intervalIntegral.integral_nonneg_of_ae_restrict hle hae2]

end LengthLowerBoundAndRigidity

/-! ### Section 2: Geodesicity of `modelGamma|_{[-ε, ε]}` and Main Minimality Theorem -/

section GeodesicAndMainTheorem

private lemma ae_ne_real_point (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]

private lemma modelGamma_affine_props {a b : ℕ} (α : ℝ → ℝ) (c d t₀ t₁ : ℝ) :
    let η : ℝ → ℝ × ℝ × ℝ := fun r ↦ modelGamma (c + d * r)
    AbsolutelyContinuousOnInterval η t₀ t₁ ∧
      (∀ r : ℝ, HasDerivAt η (0, d, 0) r) ∧
      (∀ r : ℝ, horizSpeed (modelMetric a α) η r = |d|) ∧
      (∀ r : ℝ, deriv η r ∈ TauCeti.frameDistribution (horizFrame (modelPsi b)) (η r)) := by
  intro η
  have hη_eq : η = fun r ↦ ((0 : ℝ), c + d * r, (0 : ℝ)) := funext fun r ↦ modelGamma_apply _
  have hcd : ContDiff ℝ 1 η := by rw [hη_eq]; fun_prop
  have hder : ∀ r : ℝ, HasDerivAt η (0, d, 0) r := fun r ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c + d * u) d r := by
      simpa using ((hasDerivAt_id r).const_mul d).const_add c
    have hprod : HasDerivAt (fun u : ℝ ↦ ((0 : ℝ), c + d * u, (0 : ℝ))) (0, d, 0) r :=
      (hasDerivAt_const r (0 : ℝ)).prodMk (hlin.prodMk (hasDerivAt_const r (0 : ℝ)))
    rwa [← hη_eq] at hprod
  have hspeed : ∀ r : ℝ, horizSpeed (modelMetric a α) η r = |d| := fun r ↦ by
    rw [horizSpeed_modelMetric_eq, (hder r).deriv]
    simp [η, modelGamma_apply, modelPhi_apply, Real.sqrt_sq_eq_abs]
  have hhor : ∀ r : ℝ, deriv η r ∈ TauCeti.frameDistribution (horizFrame (modelPsi b)) (η r) :=
    fun r ↦ by
      rw [(hder r).deriv, mem_frameDistribution_horizFrame_iff]
      simp [η, modelGamma_apply, modelPsi_apply]
  exact ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, hder, hspeed, hhor⟩

private lemma isHorizontalACCurveOn_modelGamma_affine {a b : ℕ} (α : ℝ → ℝ)
    {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    let η : ℝ → ℝ × ℝ × ℝ := fun r ↦ modelGamma (s + (t - s) * r)
    IsHorizontalACCurveOn modelBaseOpens (modelPsi b) η 0 1 ∧
      η 0 = modelGamma s ∧ η 1 = modelGamma t ∧
      subRiemannianLengthOn (modelMetric a α) η 0 1 = |s - t| := by
  intro η
  obtain ⟨hac, _, hspeed, hhor⟩ := modelGamma_affine_props (a := a) (b := b) α s (t - s) 0 1
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, η r ∈ modelManifoldOpens := by
    intro r hr
    have hconv : s + (t - s) * r = (1 - r) * s + r * t := by ring
    refine modelGamma_mem_modelManifoldOpens ⟨?_, ?_⟩
    · rw [hconv]
      rcases hr.1.eq_or_lt with rfl | hrp
      · simpa using hs.1
      · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hs.1] : (0 : ℝ) ≤ s + 1),
          mul_pos hrp (by linarith [ht.1] : (0 : ℝ) < t + 1)]
    · rw [hconv]
      rcases hr.1.eq_or_lt with rfl | hrp
      · simpa using hs.2
      · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          mul_pos hrp (by linarith [ht.2] : (0 : ℝ) < 1 - t)]
  have hlen : subRiemannianLengthOn (modelMetric a α) η 0 1 = |s - t| := by
    rw [subRiemannianLengthOn_apply]
    dsimp only [η]
    simp_rw [hspeed]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, abs_sub_comm]
  exact ⟨isHorizontalACCurveOn_iff.mpr ⟨zero_le_one, hmem, hac, Eventually.of_forall hhor⟩,
    by simp [η], by simp [η], hlen⟩

/-- Upper bound `d_e(γ(s), γ(t)) ≤ ENNReal.ofReal |s - t|` for all `s, t ∈ (-1, 1)`. -/
theorem subRiemannianEDist_modelGamma_le {a b : ℕ} (α : ℝ → ℝ) {s t : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    subRiemannianEDist modelBaseOpens (modelPsi b) (modelMetric a α)
        (modelGamma s) (modelGamma t) ≤ ENNReal.ofReal |s - t| := by
  obtain ⟨hhor, h0, h1, hlen⟩ := isHorizontalACCurveOn_modelGamma_affine (a := a) (b := b) α hs ht
  have hle := subRiemannianEDist_le_length (g := modelMetric a α) hhor h0 h1
  rwa [hlen] at hle

private lemma ae_horizSpeed_eq_of_eqOn {a : ℕ} {α : ℝ → ℝ} {W f : ℝ → ℝ × ℝ × ℝ}
    {c d : ℝ} (heq : EqOn W f (Icc c d)) :
    ∀ᵐ r ∂volume.restrict (Ioc c d),
      horizSpeed (modelMetric a α) W r = horizSpeed (modelMetric a α) f r := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_ne_real_point d] with r hrd hrm
  have hW_ev : W =ᶠ[𝓝 r] f :=
    eventually_of_mem (Icc_mem_nhds hrm.1 (lt_of_le_of_ne hrm.2 hrd)) fun u hu ↦ heq hu
  rw [horizSpeed_modelMetric_eq, horizSpeed_modelMetric_eq, hW_ev.deriv_eq,
    heq (Ioc_subset_Icc_self hrm)]

private lemma concat_competing_length_le {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 65)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {s t : ℝ} (hs_lo : -ε ≤ s) (hst : s ≤ t) (ht_hi : t ≤ ε)
    {w : ℝ → ℝ × ℝ × ℝ} (hw : IsHorizontalACCurveOn modelBaseOpens (modelPsi b) w 0 1)
    (hw0 : w 0 = modelGamma s) (hw1 : w 1 = modelGamma t) :
    t - s ≤ subRiemannianLengthOn (modelMetric a α) w 0 1 := by
  rcases isHorizontalACCurveOn_iff.mp hw with ⟨_, hw_mem, hw_ac, hw_deriv⟩
  have hε_lt1 : ε < 1 := by linarith
  let ηL : ℝ → ℝ × ℝ × ℝ := fun r ↦ modelGamma (-ε + (s + ε) * r)
  let ηR : ℝ → ℝ × ℝ × ℝ := fun r ↦ modelGamma (t + (ε - t) * (r - 2))
  let W : ℝ → ℝ × ℝ × ℝ := fun r ↦ if r ≤ 1 then ηL r else if r ≤ 2 then w (r - 1) else ηR r
  have hW_01 : EqOn W ηL (Icc 0 1) := fun r hr ↦ by simp [W, hr.2]
  have hW_12 : EqOn W (fun r ↦ w (r - 1)) (Icc 1 2) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | h1r
    · simp [W, ηL, hw0]
    · simp [W, not_le.mpr h1r, hr.2]
  have hW_23 : EqOn W ηR (Icc 2 3) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | h2r
    · simp only [W, not_le.mpr (by norm_num : (1 : ℝ) < 2), le_refl, ↓reduceIte, ηR]
      norm_num; rw [hw1]; simp [modelGamma_apply]
    · simp [W, show ¬ r ≤ 1 by linarith, show ¬ r ≤ 2 by linarith]
  obtain ⟨hηL_ac, _, hηL_spd, hηL_hor⟩ :=
    modelGamma_affine_props (a := a) (b := b) α (-ε) (s + ε) 0 1
  obtain ⟨hηR_ac, _, hηR_spd, hηR_hor⟩ :=
    modelGamma_affine_props (a := a) (b := b) α (t - 2 * (ε - t)) (ε - t) 2 3
  have hηR_eq : (fun r ↦ modelGamma (t - 2 * (ε - t) + (ε - t) * r)) = ηR :=
    funext fun r ↦ by congr 1; ring
  rw [hηR_eq] at hηR_ac hηR_spd hηR_hor
  have hw_shift_ac : AbsolutelyContinuousOnInterval (fun r ↦ w (r - 1)) 1 2 := by
    have hmap : MapsTo (fun r : ℝ ↦ (1 : ℝ) * r + (-1 : ℝ)) (uIcc (1 : ℝ) 2) (uIcc (0 : ℝ) 1) := by
      intro r hr; rw [uIcc_of_le (by norm_num)] at hr; rw [uIcc_of_le zero_le_one]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa [Function.comp_def, sub_eq_add_neg] using hw_ac.comp_affine 1 (-1) hmap
  have hW_ac : AbsolutelyContinuousOnInterval W 0 3 :=
    ((hηL_ac.congr (by simpa only [uIcc_of_le zero_le_one] using hW_01.symm)).trans
      (hw_shift_ac.congr (by simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using
        hW_12.symm))).trans
      (hηR_ac.congr (by simpa only [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] using hW_23.symm))
  have hW_mem : ∀ r ∈ Icc (0 : ℝ) 3, W r ∈ modelManifoldOpens := fun r hr ↦ by
    by_cases h1 : r ≤ 1
    · rw [hW_01 ⟨hr.1, h1⟩]
      refine modelGamma_mem_modelManifoldOpens ⟨?_, ?_⟩ <;> nlinarith [hr.1, h1]
    · by_cases h2 : r ≤ 2
      · rw [hW_12 ⟨(not_le.mp h1).le, h2⟩]; exact hw_mem (r - 1) ⟨by linarith, by linarith⟩
      · rw [hW_23 ⟨(not_le.mp h2).le, hr.2⟩]
        refine modelGamma_mem_modelManifoldOpens ⟨?_, ?_⟩ <;> nlinarith [not_le.mp h2, hr.2]
  have hW_deriv_mem : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 3),
      deriv W r ∈ TauCeti.frameDistribution (horizFrame (modelPsi b)) (W r) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hw_deriv
    have hpull := (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.ae hw_deriv
    filter_upwards [hpull, ae_ne_real_point 0, ae_ne_real_point 1, ae_ne_real_point 2,
      ae_ne_real_point 3] with r hr hr0 hr1 hr2 hr3 hrm
    have hr0' : 0 < r := lt_of_le_of_ne hrm.1 (Ne.symm hr0)
    have hr3' : r < 3 := lt_of_le_of_ne hrm.2 hr3
    rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
    · have hW_ev : W =ᶠ[𝓝 r] ηL := eventually_of_mem (Icc_mem_nhds hr0' hlt1) fun u hu ↦ hW_01 hu
      rw [hW_ev.deriv_eq, hW_01 ⟨hr0'.le, hlt1.le⟩]; exact hηL_hor r
    · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
      · have hW_ev : W =ᶠ[𝓝 r] fun u ↦ w (u - 1) :=
          eventually_of_mem (Icc_mem_nhds hgt1 hlt2) fun u hu ↦ hW_12 hu
        rw [hW_ev.deriv_eq, deriv_comp_sub_const w (1 : ℝ) r, hW_12 ⟨hgt1.le, hlt2.le⟩]
        exact hr ⟨by linarith, by linarith⟩
      · have hW_ev : W =ᶠ[𝓝 r] ηR := eventually_of_mem (Icc_mem_nhds hgt2 hr3') fun u hu ↦ hW_23 hu
        rw [hW_ev.deriv_eq, hW_23 ⟨hgt2.le, hr3'.le⟩]; exact hηR_hor r
  have hW_comp : IsCompetingCurveFor modelBaseOpens (modelPsi b) modelGamma (-ε) ε W 3 :=
    isCompetingCurveFor_iff.mpr ⟨by norm_num,
      isHorizontalACCurveOn_iff.mpr ⟨by norm_num, hW_mem, hW_ac, hW_deriv_mem⟩,
      by simp [W, ηL], by
      have h31 : ¬ (3 : ℝ) ≤ 1 := by norm_num
      have h32 : ¬ (3 : ℝ) ≤ 2 := by norm_num
      simp [W, h31, h32, ηR]; ring⟩
  have hW_ge := two_mul_eps_le_subRiemannianLengthOn_of_isCompetingCurveFor hq hb_le hα hε_pos
    hε_le hq_bd hW_comp
  have hW_int := intervalIntegrable_horizSpeed_modelMetric (a := a) hα (by norm_num) hW_mem hW_ac
  have hsub_int : ∀ (c d : ℝ), 0 ≤ c → c ≤ d → d ≤ 3 →
      IntervalIntegrable (horizSpeed (modelMetric a α) W) volume c d := fun c d hc hcd hd ↦
    hW_int.mono_set (by
      rw [uIcc_of_le hcd, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hc hd)
  have hsplit : subRiemannianLengthOn (modelMetric a α) W 0 3 =
      (∫ r in (0 : ℝ)..1, horizSpeed (modelMetric a α) W r) +
      (∫ r in (1 : ℝ)..2, horizSpeed (modelMetric a α) W r) +
      (∫ r in (2 : ℝ)..3, horizSpeed (modelMetric a α) W r) := by
    rw [subRiemannianLengthOn_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hsub_int 0 1 le_rfl zero_le_one (by norm_num))
        (hsub_int 1 2 zero_le_one (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals
        (hsub_int 0 2 le_rfl (by norm_num) (by norm_num))
        (hsub_int 2 3 (by norm_num) (by norm_num) le_rfl)]
  have hint01 : ∫ r in (0 : ℝ)..1, horizSpeed (modelMetric a α) W r = s + ε := by
    have hae : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), horizSpeed (modelMetric a α) W r = s + ε :=
      (ae_horizSpeed_eq_of_eqOn (a := a) (α := α) hW_01).mono fun r hr ↦ by
        rw [hr, hηL_spd r, abs_of_nonneg (by linarith)]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae]; simp
  have hint12 : ∫ r in (1 : ℝ)..2, horizSpeed (modelMetric a α) W r =
      subRiemannianLengthOn (modelMetric a α) w 0 1 := by
    have hae : ∀ᵐ r ∂volume.restrict (Ioc (1 : ℝ) 2),
        horizSpeed (modelMetric a α) W r = horizSpeed (modelMetric a α) w (r - 1) :=
      (ae_horizSpeed_eq_of_eqOn (a := a) (α := α) hW_12).mono fun r hr ↦ by
        rw [hr, horizSpeed_modelMetric_eq, horizSpeed_modelMetric_eq,
          deriv_comp_sub_const w (1 : ℝ) r]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_congr_ae hae,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_comp_sub_right (fun u ↦ horizSpeed (modelMetric a α) w u) 1,
      subRiemannianLengthOn_apply]
    norm_num
  have hint23 : ∫ r in (2 : ℝ)..3, horizSpeed (modelMetric a α) W r = ε - t := by
    have hae : ∀ᵐ r ∂volume.restrict (Ioc (2 : ℝ) 3), horizSpeed (modelMetric a α) W r = ε - t :=
      (ae_horizSpeed_eq_of_eqOn (a := a) (α := α) hW_23).mono fun r hr ↦ by
        rw [hr, hηR_spd r, abs_of_nonneg (by linarith)]
    rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3), integral_congr_ae hae]
    simp; norm_num
  linarith [hW_ge, hsplit, hint01, hint12, hint23]

/-- Exact sub-Riemannian distance along `modelGamma` on `[-ε, ε]`:
`d_e(γ(s), γ(t)) = ENNReal.ofReal |s - t|` for all `s, t ∈ [-ε, ε]`. -/
theorem subRiemannianEDist_modelGamma_eq_ofReal_abs {a b q : ℕ} (hq : b = 2 * q)
    (hb_le : b ≤ 2 * a) {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 65) (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (-ε) ε) (ht : t ∈ Icc (-ε) ε) :
    subRiemannianEDist modelBaseOpens (modelPsi b) (modelMetric a α)
        (modelGamma s) (modelGamma t) = ENNReal.ofReal |s - t| := by
  have hle_case : ∀ u ∈ Icc (-ε) ε, ∀ v ∈ Icc (-ε) ε, u ≤ v →
      subRiemannianEDist modelBaseOpens (modelPsi b) (modelMetric a α)
        (modelGamma u) (modelGamma v) = ENNReal.ofReal |u - v| := by
    intro u hu v hv huv
    have hε_lt1 : ε < 1 := by linarith
    have hu_ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv_ioo : v ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    refine le_antisymm (subRiemannianEDist_modelGamma_le α hu_ioo hv_ioo) ?_
    rw [subRiemannianEDist_apply]
    refine le_csInf ?_ ?_
    · obtain ⟨hhor, h0, h1, _⟩ :=
        isHorizontalACCurveOn_modelGamma_affine (a := a) (b := b) α hu_ioo hv_ioo
      exact ⟨_, _, ⟨hhor, h0, h1⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, hw0, hw1⟩, rfl⟩
      have hbd := concat_competing_length_le hq hb_le hα hε_pos hε_le hq_bd hu.1 huv hv.2 hw hw0 hw1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact ENNReal.ofReal_le_ofReal hbd
  rcases le_total s t with hst | hts
  · exact hle_case s hs t ht hst
  · rw [subRiemannianEDist_symm, abs_sub_comm]
    exact hle_case t ht s hs hts

/-- Quantitative sub-Riemannian geodesic theorem: under `b = 2 * q ≤ 2 * a`, `IsSmoothAlpha α`,
`0 < ε ≤ 1 / 65`, and `q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1`, `modelGamma` is a
sub-Riemannian geodesic on `Icc (-ε) ε`. -/
theorem isSubRiemannianGeodesicOn_modelGamma {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 65)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1) :
    IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi b) (modelMetric a α) modelGamma
      (Icc (-ε) ε) := by
  have hε_lt1 : ε < 1 := by linarith
  refine isSubRiemannianGeodesicOn_iff.mpr ⟨?_, fun s hs t ht ↦
    subRiemannianEDist_modelGamma_eq_ofReal_abs hq hb_le hα hε_pos hε_le hq_bd hs ht⟩
  exact (isHorizontalOnInterval_modelGamma_Ioo b).mono
    ⟨0, by linarith, hε_pos.le⟩ ordConnected_Icc fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Every subsegment `modelGamma|_{[s, t]}` inside `[-ε, ε]` is a sub-Riemannian
length minimizer. -/
theorem isLengthMinimizerOn_modelGamma {a b q : ℕ} (hq : b = 2 * q) (hb_le : b ≤ 2 * a)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 65)
    (hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (-ε) ε) (ht : t ∈ Icc (-ε) ε) (hst : s ≤ t) :
    IsLengthMinimizerOn modelBaseOpens (modelPsi b) (modelMetric a α) modelGamma s t := by
  have hε_lt1 : ε < 1 := by linarith
  refine isLengthMinimizerOn_iff.mpr ⟨isHorizontalACCurveOn_modelGamma b
    (by linarith [hs.1]) hst (by linarith [ht.2]), ?_⟩
  rw [subRiemannianLengthOn_modelGamma,
    subRiemannianEDist_modelGamma_eq_ofReal_abs hq hb_le hα hε_pos hε_le hq_bd hs ht,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Existence of a uniform geodesic neighborhood around the degeneracy point: for `a, b : ℕ` with
`b ≤ 2 * a` and `Even b`, there exists `ε ∈ (0, 1)` (depending only on `b`) such that for every
smooth admissible `α ∈ C^∞((-1, 1), [0, 1])`, `modelGamma` is a sub-Riemannian geodesic on
`Icc (-ε) ε` for `(modelBaseOpens, modelPsi b, modelMetric a α)`. -/
theorem exists_eps_isSubRiemannianGeodesicOn_modelGamma {a b : ℕ}
    (hb_le : b ≤ 2 * a) (hb_even : Even b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ α : ℝ → ℝ, IsSmoothAlpha α →
      IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi b) (modelMetric a α)
        modelGamma (Icc (-ε) ε) := by
  obtain ⟨q, hq_add⟩ := hb_even
  have hq : b = 2 * q := by omega
  let ε : ℝ := 1 / (65 * (2 + (b : ℝ)))
  have hb2_pos : (0 : ℝ) < 2 + (b : ℝ) := by positivity
  have hb2_ge : (1 : ℝ) ≤ 2 + (b : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 65 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε_lt1 : ε < 1 := by linarith
  have hq_bd : q = 0 ∨ (2 + (b : ℝ)) * (8 * ε) ^ q ≤ 1 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h8ε_le : 8 * ε ≤ 1 / (2 + (b : ℝ)) := by
        dsimp [ε]; rw [mul_one_div, div_le_div_iff₀ (by positivity) hb2_pos]; linarith
      have hpow1 : (1 / (2 + (b : ℝ))) ^ q ≤ 1 / (2 + (b : ℝ)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
        rw [pow_succ']
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
      have htot := (pow_le_pow_left₀ (by positivity) h8ε_le q).trans hpow1
      calc
        (2 + (b : ℝ)) * (8 * ε) ^ q ≤ (2 + (b : ℝ)) * (1 / (2 + (b : ℝ))) :=
            mul_le_mul_of_nonneg_left htot hb2_pos.le
        _ = 1 := mul_one_div_cancel hb2_pos.ne'
  exact ⟨ε, hε_pos, hε_lt1, fun α hα ↦
    isSubRiemannianGeodesicOn_modelGamma hq hb_le hα hε_pos hε_le hq_bd⟩

/-- Real-valued sub-Riemannian distance corollary along `modelGamma`: whenever `modelGamma` is a
sub-Riemannian geodesic on `Icc (-ε) ε`,
`subRiemannianDist ... (modelGamma s) (modelGamma t) = |s - t|` for all `s, t ∈ Icc (-ε) ε`. -/
theorem subRiemannianDist_modelGamma_eq_abs {a b : ℕ} {α : ℝ → ℝ} {ε : ℝ}
    (hgeo : IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi b) (modelMetric a α)
      modelGamma (Icc (-ε) ε))
    {s t : ℝ} (hs : s ∈ Icc (-ε) ε) (ht : t ∈ Icc (-ε) ε) :
    subRiemannianDist modelBaseOpens (modelPsi b) (modelMetric a α)
      (modelGamma s) (modelGamma t) = |s - t| := by
  rw [subRiemannianDist_apply, (isSubRiemannianGeodesicOn_iff.mp hgeo).2 s hs t ht,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end GeodesicAndMainTheorem

end Papers.arxiv_2505_11284
