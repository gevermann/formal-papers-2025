/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2511_04870.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Characterization of Multivariate Laws via Interpoint Distance Distributions

Main characterization theorem (`\label{thm::Main}`, `\label{eqn::Maa_Thm}`) and the oscillating
non-convergent volume-ratio remark (Section 2, Remark 2, lines 363--385).

## Main declarations

- `Papers.«arxiv-2511.04870».dist_identDistrib_of_ae_eq`: forward implication showing `f =ᵐ[μ] g`
  implies equality of within-sample and between-sample interpoint distance distributions.
- `Papers.«arxiv-2511.04870».ae_eq_of_dist_identDistrib`: converse implication showing equality of
  within-sample and between-sample interpoint distance distributions implies `f =ᵐ[μ] g`.
- `Papers.«arxiv-2511.04870».main_characterization`: equivalence
  `f =ᵐ[μ] g ↔ h(X₁, X₂) ≃ᵈ h(Y₁, Y₂) ≃ᵈ h(X₃, Y₃)` under volume regularity, $h$-Lebesgue
  differentiability, uniformly bounded centered oscillations, and weighted $L^1$/$L^2$
  integrability (`\label{thm::Main}`, `\label{eqn::Maa_Thm}`).
- `Papers.«arxiv-2511.04870».oscillating_volumeRatio_nonconvergent`: explicit construction of a
  volume-regular distance on `ℝ^k` whose volume ratio `δ_t(x, y)` fails to converge as `t → 0⁺`
  (Section 2, Remark 2, lines 363--385).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - `\label{thm::Main}`, `\label{eqn::Maa_Thm}`, `\label{eqn::Ps}`: `dist_identDistrib_of_ae_eq`,
    `ae_eq_of_dist_identDistrib`, `main_characterization`
  - Remark (lines 363--385): `oscillating_volumeRatio_nonconvergent`

## Formalization notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section MainCharacterization

/-- Forward direction of the characterization theorem: if `f =ᵐ[μ] g`, then the within-sample
and between-sample interpoint distance distributions agree (`h(X₁, X₂) ≃ᵈ h(Y₁, Y₂) ≃ᵈ h(X₃, Y₃)`).
-/
theorem dist_identDistrib_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f)
    (hX₃ : HasDensityLaw P μ X₃ f) (hY₁ : HasDensityLaw P μ Y₁ g)
    (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hfg : f =ᵐ[μ] g) :
    IdentDistrib (fun u ↦ h (X₁ u) (X₂ u)) (fun u ↦ h (Y₁ u) (Y₂ u)) P P ∧
      IdentDistrib (fun u ↦ h (Y₁ u) (Y₂ u)) (fun u ↦ h (X₃ u) (Y₃ u)) P P := by
  have hν : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    withDensity_congr_ae (hfg.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  have hf_prob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hX₁.1.2.2.1
        (Filter.Eventually.of_forall hX₁.1.2.1),
      hX₁.1.2.2.2, ENNReal.ofReal_one]
  have hg_prob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hY₁.1.2.2.1
        (Filter.Eventually.of_forall hY₁.1.2.1),
      hY₁.1.2.2.2, ENNReal.ofReal_one]
  have hlaw_X12 : HasLaw (fun u ↦ (X₁ u, X₂ u))
      ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) P := by
    refine ⟨hX₁.2.aemeasurable.prodMk hX₂.2.aemeasurable, ?_⟩
    have hsf1 : SigmaFinite (P.map X₁) := hX₁.2.map_eq ▸ inferInstance
    have hsf2 : SigmaFinite (P.map X₂) := hX₂.2.map_eq ▸ inferInstance
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hX₁.2.aemeasurable hX₂.2.aemeasurable
      hsf1 hsf2).mp hX12, hX₁.2.map_eq, hX₂.2.map_eq]
  have hlaw_Y12 : HasLaw (fun u ↦ (Y₁ u, Y₂ u))
      ((μ.withDensity (fun x ↦ ENNReal.ofReal (g x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))) P := by
    refine ⟨hY₁.2.aemeasurable.prodMk hY₂.2.aemeasurable, ?_⟩
    have hsf1 : SigmaFinite (P.map Y₁) := hY₁.2.map_eq ▸ inferInstance
    have hsf2 : SigmaFinite (P.map Y₂) := hY₂.2.map_eq ▸ inferInstance
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hY₁.2.aemeasurable hY₂.2.aemeasurable
      hsf1 hsf2).mp hY12, hY₁.2.map_eq, hY₂.2.map_eq]
  have hlaw_XY3 : HasLaw (fun u ↦ (X₃ u, Y₃ u))
      ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))) P := by
    refine ⟨hX₃.2.aemeasurable.prodMk hY₃.2.aemeasurable, ?_⟩
    have hsf1 : SigmaFinite (P.map X₃) := hX₃.2.map_eq ▸ inferInstance
    have hsf2 : SigmaFinite (P.map Y₃) := hY₃.2.map_eq ▸ inferInstance
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hX₃.2.aemeasurable hY₃.2.aemeasurable
      hsf1 hsf2).mp hXY3, hX₃.2.map_eq, hY₃.2.map_eq]
  rw [← hν] at hlaw_Y12 hlaw_XY3
  have hpair12 : IdentDistrib (fun u ↦ (X₁ u, X₂ u)) (fun u ↦ (Y₁ u, Y₂ u)) P P :=
    hlaw_X12.identDistrib hlaw_Y12
  have hpair23 : IdentDistrib (fun u ↦ (Y₁ u, Y₂ u)) (fun u ↦ (X₃ u, Y₃ u)) P P :=
    hlaw_Y12.identDistrib hlaw_XY3
  exact ⟨hpair12.comp hh, hpair23.comp hh⟩

/-- Converse direction of Theorem 3 (`\label{thm::Main}`): equality of within-sample and
between-sample interpoint distance distributions implies `f =ᵐ[μ] g`. -/
theorem ae_eq_of_dist_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f)
    (hX₃ : HasDensityLaw P μ X₃ f) (hY₁ : HasDensityLaw P μ Y₁ g)
    (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h f x)
    (hg_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h g x)
    (hf_osc : HasUnifBoundedCenteredOsc μ h f)
    (hg_osc : HasUnifBoundedCenteredOsc μ h g)
    (hfδ : Integrable (fun x ↦ f x * δ x ξ) μ)
    (hgδ : Integrable (fun x ↦ g x * δ x ξ) μ)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ)
    (hdist : IdentDistrib (fun ω ↦ h (X₁ ω) (X₂ ω)) (fun ω ↦ h (Y₁ ω) (Y₂ ω)) P P ∧
      IdentDistrib (fun ω ↦ h (Y₁ ω) (Y₂ ω)) (fun ω ↦ h (X₃ ω) (Y₃ ω)) P P) :
    f =ᵐ[μ] g := by
  obtain ⟨ε₁, c, C₁, hε₁, hc, hC₁, _, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  have hf_sq_δ : Integrable (fun x ↦ f x * f x * δ x ξ) μ := by
    simpa [sq] using hf2δ
  have hg_sq_δ : Integrable (fun x ↦ g x * g x * δ x ξ) μ := by
    simpa [sq] using hg2δ
  obtain ⟨ε₂, hε₂, hdata_ff⟩ := integrable_ball_data_of_osc hh hreg hX₁.1.1 hX₁.1.2.1
    hX₂.1.1 hX₂.1.2.1 hX₂.1.2.2.1 hfδ hf_sq_δ hf_osc
  obtain ⟨ε₃, hε₃, hdata_gg⟩ := integrable_ball_data_of_osc hh hreg hY₁.1.1 hY₁.1.2.1
    hY₂.1.1 hY₂.1.2.1 hY₂.1.2.2.1 hgδ hg_sq_δ hg_osc
  obtain ⟨ε₄', hε₄', hfg_rat_of⟩ :=
    integrable_mul_volumeRatio_of_sq_mul hh hreg hX₃.1.1 hY₃.1.1 hf2δ hg2δ
  obtain ⟨ε₄'', C₂g, hε₄'', hC₂g, hae_osc_g⟩ :=
    (hasUnifBoundedCenteredOsc_iff _ _ _).mp hg_osc
  let ε := min ε₁ (min ε₂ (min ε₃ (min ε₄' ε₄'')))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (lt_min hε₄' hε₄'')))
  have hosc_ff : Tendsto (fun t ↦ ∫ x, f x * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_centered_osc_integral_zero hreg hX₁.1.2.1 hfδ hf_diff hf_osc
      (by filter_upwards [Ioo_mem_nhdsGT hε₂] with t ht; exact (hdata_ff t ht).2.2.2.1.1)
  have hosc_gg : Tendsto (fun t ↦ ∫ x, g x * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_centered_osc_integral_zero hreg hY₁.1.2.1 hgδ hg_diff hg_osc
      (by filter_upwards [Ioo_mem_nhdsGT hε₃] with t ht; exact (hdata_gg t ht).2.2.2.1.1)
  have hosc_fg_data : ∀ t ∈ Ioo (0 : ℝ) (min ε₁ ε₄''),
      (∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤) ∧
      (∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ) ∧
      Integrable (fun x ↦ f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ := by
    intro t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 ε₄'' := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hΦx : ∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ := by
      filter_upwards [hae_reg] with x hx; exact ⟨(hx.2.2 t ht₁).1, (hx.2.2 t ht₁).2.1⟩
    have hgx_int : ∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ :=
      Filter.Eventually.of_forall fun _ ↦ hY₃.1.2.2.1.integrableOn
    have hint_sub : AEStronglyMeasurable (fun x ↦ ∫ y in hBall h x t, (g y - g x) ∂μ) μ := by
      have hm1 : AEStronglyMeasurable
          (fun x ↦ (∫ y in hBall h x t, g y ∂μ) - g x * hBallVolume μ h x t) μ :=
        ((aestronglyMeasurable_mul_ballIntegral hh
          (aestronglyMeasurable_const (b := (1 : ℝ))) hY₃.1.1 t).congr
          (Filter.Eventually.of_forall fun x ↦ by simp)).sub
          (hY₃.1.1.mul (aestronglyMeasurable_hBallVolume hh t))
      refine hm1.congr ?_
      filter_upwards [hΦx, hgx_int] with x ⟨_, hx_fin⟩ hgx
      rw [integral_sub hgx (integrableOn_const hx_fin.ne), setIntegral_const, Measure.real,
        smul_eq_mul, mul_comm, hBallVolume_def]
    have hae_m : AEStronglyMeasurable (fun x ↦ f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ :=
      (hX₃.1.1.mul (aestronglyMeasurable_volumeRatio hh ξ t)).mul
        ((hint_sub.aemeasurable.div
          (aestronglyMeasurable_hBallVolume hh t).aemeasurable).aestronglyMeasurable)
    refine ⟨hΦx, hgx_int, (hfδ.const_mul (C₁ * C₂g)).mono' hae_m ?_⟩
    filter_upwards [hae_reg, hae_osc_g] with x hx_reg hx_osc
    obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
    obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hvol t ht₁
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
      div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
    have havg_le : |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t| ≤ C₂g := by
      rw [abs_div, abs_of_pos hΦx_pos]
      exact (div_le_div_of_nonneg_right abs_integral_le_integral_abs hΦx_pos.le).trans
        (hx_osc t ht₂)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hX₃.1.2.1 x), abs_of_nonneg hrat_nn]
    calc f x * volumeRatio μ h x ξ t *
          |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t|
        ≤ f x * (C₁ * δ x ξ) * C₂g :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrat_hi (hX₃.1.2.1 x)) havg_le
            (abs_nonneg _) (mul_nonneg (hX₃.1.2.1 x) (mul_nonneg hC₁.le hδ_pos.le))
      _ = C₁ * C₂g * (f x * δ x ξ) := by ring
  have hosc_fg : Tendsto (fun t ↦ ∫ x, f x * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_centered_osc_integral_zero hreg hX₃.1.2.1 hfδ hg_diff hg_osc
      (by filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₄'')] with t ht
          exact (hosc_fg_data t ht).2.2.1)
  have hcomb : ∀ᶠ t in 𝓝[>] 0,
      ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ =
        -(∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) -
        (∫ x, g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) +
        2 * ∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 ε₂ :=
      ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have ht₃ : t ∈ Ioo 0 ε₃ :=
      ⟨ht.1, lt_of_lt_of_le ht.2
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have ht₄' : t ∈ Ioo 0 ε₄' :=
      ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
    have ht₄'' : t ∈ Ioo 0 ε₄'' :=
      ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
    have ht₁₄'' : t ∈ Ioo 0 (min ε₁ ε₄'') := ⟨ht.1, lt_min ht₁.2 ht₄''.2⟩
    obtain ⟨hΦx₂, hfx₂, hff₂, hosc₂, hprod₂⟩ := hdata_ff t ht₂
    obtain ⟨hΦx₃, hgx₃, hgg₃, hosc₃, hprod₃⟩ := hdata_gg t ht₃
    obtain ⟨hΦx₄, hgx₄, hosc₄⟩ := hosc_fg_data t ht₁₄''
    have hprod₄ : Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ := hfg_rat_of t ht₄'
    have hΦξ : 0 < hBallVolume μ h ξ t :=
      ENNReal.toReal_pos (hξ_meas t ht₁).1.ne' (hξ_meas t ht₁).2.ne
    have hfg₄ : Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ := by
      have hsum : Integrable (fun x ↦ hBallVolume μ h ξ t * (f x * volumeRatio μ h x ξ t *
          ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) +
          f x * g x * volumeRatio μ h x ξ t)) μ :=
        (hosc₄.add hprod₄).const_mul (hBallVolume μ h ξ t)
      refine hsum.mono' (aestronglyMeasurable_mul_ballIntegral hh hX₃.1.1 hY₃.1.1 t) ?_
      filter_upwards [hΦx₄, hgx₄] with x ⟨hx_pos, hx_fin⟩ hgx
      have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
      have hsub : ∫ y in hBall h x t, g y ∂μ =
          (∫ y in hBall h x t, (g y - g x) ∂μ) + g x * hBallVolume μ h x t := by
        rw [integral_sub hgx (integrableOn_const hx_fin.ne), setIntegral_const, Measure.real,
          smul_eq_mul, mul_comm, hBallVolume_def]
        ring
      have heq : hBallVolume μ h ξ t * (f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) +
          f x * g x * volumeRatio μ h x ξ t) = f x * ∫ y in hBall h x t, g y ∂μ := by
        rw [hsub, volumeRatio_def]
        field_simp [hΦξ.ne', hΦx_pos.ne']
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hX₃.1.2.1 x)
        (integral_nonneg fun y ↦ hY₃.1.2.1 y))]
    have h1 := prob_h_lt_div_phi_eq hh hX12 hX₁ hX₂ ξ t hΦξ hΦx₂ hfx₂ hff₂ hosc₂ hprod₂
    have h2 := prob_h_lt_div_phi_eq hh hY12 hY₁ hY₂ ξ t hΦξ hΦx₃ hgx₃ hgg₃ hosc₃ hprod₃
    have h3 := prob_h_lt_div_phi_eq hh hXY3 hX₃ hY₃ ξ t hΦξ hΦx₄ hgx₄ hfg₄ hosc₄ hprod₄
    have hP12 : P {u | h (X₁ u) (X₂ u) < t} = P {u | h (Y₁ u) (Y₂ u) < t} :=
      hdist.1.measure_mem_eq measurableSet_Iio
    have hP23 : P {u | h (Y₁ u) (Y₂ u) < t} = P {u | h (X₃ u) (Y₃ u) < t} :=
      hdist.2.measure_mem_eq measurableSet_Iio
    have hzero :
        (∫ x, f x * f x * volumeRatio μ h x ξ t ∂μ) +
          (∫ x, g x * g x * volumeRatio μ h x ξ t ∂μ) -
          2 * ∫ x, f x * g x * volumeRatio μ h x ξ t ∂μ =
        -(∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) -
        (∫ x, g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) +
        2 * ∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ := by
      have h1' : (P {u | h (X₁ u) (X₂ u) < t}).toReal / hBallVolume μ h ξ t =
          (P {u | h (Y₁ u) (Y₂ u) < t}).toReal / hBallVolume μ h ξ t := by rw [hP12]
      have h2' : (P {u | h (Y₁ u) (Y₂ u) < t}).toReal / hBallVolume μ h ξ t =
          (P {u | h (X₃ u) (Y₃ u) < t}).toReal / hBallVolume μ h ξ t := by rw [hP23]
      linarith [h1, h2, h3, h1', h2']
    have hsq_eq :
        ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ =
          (∫ x, f x * f x * volumeRatio μ h x ξ t ∂μ) +
            (∫ x, g x * g x * volumeRatio μ h x ξ t ∂μ) -
            2 * ∫ x, f x * g x * volumeRatio μ h x ξ t ∂μ := by
      have h1_congr :
          ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ =
            ∫ x, (f x * f x * volumeRatio μ h x ξ t + g x * g x * volumeRatio μ h x ξ t) -
              (2 * (f x * g x * volumeRatio μ h x ξ t)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      exact h1_congr.trans ((integral_sub (μ := μ)
        (f := fun x ↦ f x * f x * volumeRatio μ h x ξ t + g x * g x * volumeRatio μ h x ξ t)
        (g := fun x ↦ 2 * (f x * g x * volumeRatio μ h x ξ t))
        (hprod₂.add hprod₃) (hprod₄.const_mul 2)).trans (by
          rw [integral_add hprod₂ hprod₃, integral_const_mul]))
    rw [hsq_eq, hzero]
  have hlim_rhs : Tendsto (fun t ↦
      -(∫ x, f x * volumeRatio μ h x ξ t *
          ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) -
      (∫ x, g x * volumeRatio μ h x ξ t *
          ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) +
      2 * ∫ x, f x * volumeRatio μ h x ξ t *
          ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hosc_ff.neg.sub hosc_gg).add (hosc_fg.const_mul 2))
  have hlim_sq : Tendsto (fun t ↦ ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ)
      (𝓝[>] 0) (𝓝 0) :=
    hlim_rhs.congr' (hcomb.mono fun _ h ↦ h.symm)
  have hlim_seq : Tendsto (fun n : ℕ ↦
      ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ)) ∂μ) atTop (𝓝 0) := by
    refine hlim_sq.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 : Tendsto (fun n : ℕ ↦ ε / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0
    · filter_upwards with n
      exact div_pos hε (by positivity)
  have hseq_tendsto_enn : Tendsto (fun n : ℕ ↦
      ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ))) ∂μ)
      atTop (𝓝 0) := by
    have heq_seq : (fun n : ℕ ↦
        ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ))) ∂μ) =
        (fun n : ℕ ↦ ENNReal.ofReal
          (∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ)) ∂μ)) := by
      ext n
      have ht_mem : ε / (n + 2 : ℝ) ∈ Ioo 0 ε :=
        ⟨div_pos hε (by positivity), div_lt_self hε (by linarith)⟩
      have ht₂ : ε / (n + 2 : ℝ) ∈ Ioo 0 ε₂ :=
        ⟨ht_mem.1, lt_of_lt_of_le ht_mem.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
      have ht₃ : ε / (n + 2 : ℝ) ∈ Ioo 0 ε₃ :=
        ⟨ht_mem.1, lt_of_lt_of_le ht_mem.2
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have ht₄' : ε / (n + 2 : ℝ) ∈ Ioo 0 ε₄' :=
        ⟨ht_mem.1, lt_of_lt_of_le ht_mem.2 ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
      have hsq_int : Integrable (fun x ↦
          (f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ))) μ := by
        refine (((hdata_ff _ ht₂).2.2.2.2.add (hdata_gg _ ht₃).2.2.2.2).sub
          ((hfg_rat_of _ ht₄').const_mul 2)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (sq_nonneg _)
          (div_nonneg (hBallVolume_nonneg _ _ _ _) (hBallVolume_nonneg _ _ _ _)))]
    rw [heq_seq]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hlim_seq |>.trans_eq
      (by simp)
  let F : ℕ → X → ℝ≥0∞ :=
    fun n x ↦ ENNReal.ofReal ((f x - g x) ^ 2 * volumeRatio μ h x ξ (ε / (n + 2 : ℝ)))
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hX₁.1.1.sub hY₁.1.1).pow 2).mul
        (aestronglyMeasurable_volumeRatio hh ξ (ε / (n + 2 : ℝ)))).aemeasurable)
  have hFatou : ∫⁻ x, Filter.liminf (fun n ↦ F n x) atTop ∂μ ≤
      Filter.liminf (fun n ↦ ∫⁻ x, F n x ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le' hF_meas
  have hliminf_zero : Filter.liminf (fun n ↦ ∫⁻ x, F n x ∂μ) atTop = 0 :=
    hseq_tendsto_enn.liminf_eq
  have hliminf_eq_zero : ∫⁻ x, Filter.liminf (fun n ↦ F n x) atTop ∂μ = 0 :=
    le_antisymm (hFatou.trans_eq hliminf_zero) bot_le
  have hae_liminf_zero : (fun x ↦ Filter.liminf (fun n ↦ F n x) atTop) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' (AEMeasurable.liminf hF_meas)).mp hliminf_eq_zero
  filter_upwards [hae_liminf_zero, hae_reg] with x hx_zero hx_reg
  obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
  have hle_F : ∀ n : ℕ, ENNReal.ofReal ((f x - g x) ^ 2 * (c * δ x ξ)) ≤ F n x := fun n ↦ by
    have ht₁ : ε / (n + 2 : ℝ) ∈ Ioo 0 ε₁ :=
      ⟨div_pos hε (by positivity),
        lt_of_lt_of_le (div_lt_self hε (by linarith)) (min_le_left _ _)⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hvol _ ht₁).2.2.1 (sq_nonneg _))
  have hle_liminf : ENNReal.ofReal ((f x - g x) ^ 2 * (c * δ x ξ)) ≤
      Filter.liminf (fun n ↦ F n x) atTop :=
    Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ (Filter.Eventually.of_forall hle_F)
  rw [hx_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_liminf
  have hprod0 : (f x - g x) ^ 2 * (c * δ x ξ) = 0 :=
    le_antisymm hle_liminf (mul_nonneg (sq_nonneg _) (mul_pos hc hδ_pos).le)
  rcases mul_eq_zero.mp hprod0 with hsq0 | hcδ0
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · exact absurd hcδ0 (mul_pos hc hδ_pos).ne'

/-- **Theorem 3** (`\label{thm::Main}`, `\label{eqn::Maa_Thm}`): Let `h : X × X → [0, ∞)` be a
volume-regular generalized distance function with respect to `μ` at `ξ`, and let `X₁, X₂, X₃`
(i.i.d. with density `f`) and `Y₁, Y₂, Y₃` (i.i.d. with density `g`) be pairwise independent. If
`f` and `g` are `h`-Lebesgue differentiable a.e., have uniformly bounded centered oscillations, and
satisfy `f·δ(·, ξ), g·δ(·, ξ), f²·δ(·, ξ), g²·δ(·, ξ) ∈ L¹(μ)`, then
`f =ᵐ[μ] g ↔ h(X₁, X₂) ≃ᵈ h(Y₁, Y₂) ≃ᵈ h(X₃, Y₃)`. -/
theorem main_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f)
    (hX₃ : HasDensityLaw P μ X₃ f) (hY₁ : HasDensityLaw P μ Y₁ g)
    (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h f x)
    (hg_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h g x)
    (hf_osc : HasUnifBoundedCenteredOsc μ h f)
    (hg_osc : HasUnifBoundedCenteredOsc μ h g)
    (hfδ : Integrable (fun x ↦ f x * δ x ξ) μ)
    (hgδ : Integrable (fun x ↦ g x * δ x ξ) μ)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ) :
    f =ᵐ[μ] g ↔
      (IdentDistrib (fun ω ↦ h (X₁ ω) (X₂ ω)) (fun ω ↦ h (Y₁ ω) (Y₂ ω)) P P ∧
        IdentDistrib (fun ω ↦ h (Y₁ ω) (Y₂ ω)) (fun ω ↦ h (X₃ ω) (Y₃ ω)) P P) :=
  ⟨dist_identDistrib_of_ae_eq hh hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3,
   ae_eq_of_dist_identDistrib hh hreg hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
     hf_diff hg_diff hf_osc hg_osc hfδ hgδ hf2δ hg2δ⟩

end MainCharacterization

section OscillatingRatioRemark

private noncomputable def oscRadius (ε : ℝ) (a t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t * (1 + ε * a * Real.sin (Real.log (1 / t)))

private lemma oscRadius_pos_apply (ε a t : ℝ) (ht : 0 < t) :
    oscRadius ε a t = t * (1 + ε * a * Real.sin (Real.log (1 / t))) := by
  simp [oscRadius, ht.not_ge]

private lemma oscRadius_nonpos (ε a t : ℝ) (ht : t ≤ 0) : oscRadius ε a t = 0 := by
  simp [oscRadius, ht]

private lemma hasDerivAt_oscRadius {ε a t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscRadius ε a)
      (1 + ε * a * (Real.sin (Real.log (1 / t)) - Real.cos (Real.log (1 / t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-t⁻¹) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hlog := (Real.hasDerivAt_log (inv_ne_zero ht.ne')).comp t hinv
    have hder : t⁻¹⁻¹ * -(t ^ 2)⁻¹ = -t⁻¹ := by field_simp [ht.ne']
    have hlog' := hlog.congr_deriv hder
    have hfun : (Real.log ∘ Inv.inv) = fun s : ℝ ↦ Real.log (1 / s) := by
      ext s; simp [one_div]
    rwa [hfun] at hlog'
  have hsin : HasDerivAt (fun s : ℝ ↦ 1 + ε * a * Real.sin (Real.log (1 / s)))
      (ε * a * (Real.cos (Real.log (1 / t)) * (-t⁻¹))) t := by
    simpa [mul_assoc] using ((h1.sin).const_mul (ε * a)).const_add 1
  have hmul := (hasDerivAt_id t).mul hsin
  have hcongr : ∀ᶠ s in 𝓝 t, s * (1 + ε * a * Real.sin (Real.log (1 / s))) = oscRadius ε a s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (oscRadius_pos_apply ε a s hs).symm
  refine (hmul.congr_of_eventuallyEq (Filter.EventuallyEq.symm hcongr)).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [ht.ne']
  ring

private lemma oscRadius_bounds {ε a t : ℝ} (hε : 0 ≤ ε) (ha : |a| ≤ 1)
    (ht : 0 ≤ t) : (1 - ε) * t ≤ oscRadius ε a t ∧ oscRadius ε a t ≤ (1 + ε) * t := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [oscRadius_nonpos]
  rw [oscRadius_pos_apply ε a t htpos]
  have hsin : |ε * a * Real.sin (Real.log (1 / t))| ≤ ε := by
    calc |ε * a * Real.sin (Real.log (1 / t))|
        = |ε| * |a| * |Real.sin (Real.log (1 / t))| := by simp [abs_mul]
      _ ≤ ε * 1 * 1 := by
          gcongr
          · rw [abs_of_nonneg hε]
          · exact Real.abs_sin_le_one _
      _ = ε := by ring
  have hlo : -ε ≤ ε * a * Real.sin (Real.log (1 / t)) := neg_le_of_abs_le hsin
  have hhi : ε * a * Real.sin (Real.log (1 / t)) ≤ ε := le_of_abs_le hsin
  exact ⟨by nlinarith, by nlinarith⟩

private lemma continuousOn_oscRadius_nonneg {ε a : ℝ} (hε : 0 ≤ ε) (ha : |a| ≤ 1) :
    ContinuousOn (oscRadius ε a) (Ici 0) := by
  have hpos_cont : ContinuousOn (oscRadius ε a) (Ioi 0) :=
    fun t ht ↦ (hasDerivAt_oscRadius ht).continuousAt.continuousWithinAt
  have h0_cont : ContinuousWithinAt (oscRadius ε a) (Ici 0) 0 := by
    rw [ContinuousWithinAt, oscRadius_nonpos ε a 0 le_rfl]
    have hlin1 : Tendsto (fun t : ℝ ↦ (1 - ε) * t) (𝓝[≥] 0) (𝓝 0) := by
      have h := ((continuous_id.const_mul (1 - ε)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      simpa only [id_eq, mul_zero] using h
    have hlin2 : Tendsto (fun t : ℝ ↦ (1 + ε) * t) (𝓝[≥] 0) (𝓝 0) := by
      have h := ((continuous_id.const_mul (1 + ε)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      simpa only [id_eq, mul_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlin1 hlin2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (oscRadius_bounds hε ha ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (oscRadius_bounds hε ha ht).2
  intro x hx
  rcases hx.eq_or_lt with rfl | hxpos
  · exact h0_cont
  · exact (hpos_cont x hxpos).continuousAt (isOpen_Ioi.mem_nhds hxpos) |>.continuousWithinAt

private lemma strictMonoOn_oscRadius_nonneg {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (ha : |a| ≤ 1) : StrictMonoOn (oscRadius ε a) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_oscRadius_nonneg hε ha) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_oscRadius hx).deriv]
  have htrig : |Real.sin (Real.log (1 / x)) - Real.cos (Real.log (1 / x))| ≤ 2 := by
    calc |Real.sin (Real.log (1 / x)) - Real.cos (Real.log (1 / x))|
        ≤ |Real.sin (Real.log (1 / x))| + |Real.cos (Real.log (1 / x))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hbound : |ε * a * (Real.sin (Real.log (1 / x)) - Real.cos (Real.log (1 / x)))| ≤ 1 / 2 := by
    calc |ε * a * (Real.sin (Real.log (1 / x)) - Real.cos (Real.log (1 / x)))|
        = |ε| * |a| * |Real.sin (Real.log (1 / x)) - Real.cos (Real.log (1 / x))| := by
          simp [abs_mul]
      _ ≤ (1 / 4) * 1 * 2 := by gcongr; rwa [abs_of_nonneg hε]
      _ = 1 / 2 := by norm_num
  linarith [neg_le_of_abs_le hbound]

private noncomputable def oscInv (ε a r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else sSup {t : ℝ | 0 ≤ t ∧ oscRadius ε a t ≤ r}

private lemma oscInv_nonneg {ε a r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ha : |a| ≤ 1) :
    0 ≤ oscInv ε a r := by
  by_cases hr : r ≤ 0
  · simp [oscInv, hr]
  · simp only [oscInv, hr, ↓reduceIte]
    have hne : {t : ℝ | 0 ≤ t ∧ oscRadius ε a t ≤ r}.Nonempty :=
      ⟨0, le_rfl, by simp [oscRadius_nonpos, (not_le.mp hr).le]⟩
    have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ oscRadius ε a t ≤ r} := by
      refine ⟨2 * r, fun t ⟨ht0, htr⟩ ↦ ?_⟩
      have hlo := (oscRadius_bounds hε ha ht0).1
      nlinarith
    exact le_csSup hbdd ⟨le_rfl, by simp [oscRadius_nonpos, (not_le.mp hr).le]⟩

private lemma oscInv_lt_iff {ε a r t : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ha : |a| ≤ 1)
    (hr : 0 ≤ r) (ht : 0 < t) : oscInv ε a r < t ↔ r < oscRadius ε a t := by
  have hmono := strictMonoOn_oscRadius_nonneg hε hε' ha
  have hcont := continuousOn_oscRadius_nonneg hε ha
  by_cases hr0 : r = 0
  · subst hr0
    simp only [oscInv, le_rfl, ↓reduceIte]
    have hrad_pos : 0 < oscRadius ε a t := by
      have := (oscRadius_bounds hε ha ht.le).1
      nlinarith
    simp [ht, hrad_pos]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ oscRadius ε a s ≤ r}
  have hS_ne : S.Nonempty :=
    ⟨0, le_rfl, by simp [oscRadius_nonpos, hr]⟩
  have hS_bdd : BddAbove S :=
    ⟨2 * r, fun s ⟨hs0, hsr⟩ ↦ by nlinarith [(oscRadius_bounds hε ha hs0).1]⟩
  have hsup_ge : 0 ≤ sSup S :=
    le_csSup hS_bdd ⟨le_rfl, by simp [oscRadius_nonpos, hr]⟩
  have hsup_eq : oscRadius ε a (sSup S) = r := by
    have hclosed : IsClosed (Ici (0 : ℝ) ∩ {s : ℝ | oscRadius ε a s ≤ r}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hmem : sSup S ∈ Ici (0 : ℝ) ∩ {s : ℝ | oscRadius ε a s ≤ r} :=
      hclosed.csSup_mem hS_ne hS_bdd
    refine le_antisymm hmem.2 ?_
    by_contra hlt
    push Not at hlt
    let s₀ := sSup S
    have hball : ∃ δ > 0, ∀ s ∈ Ici (0 : ℝ), |s - s₀| < δ → oscRadius ε a s < r := by
      have hnh := (hcont s₀ hmem.1).eventually (Iio_mem_nhds hlt)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnh
      exact ⟨δ, hδ, fun s hs hdist ↦ hsub ⟨by simpa [Real.dist_eq] using hdist, hs⟩⟩
    obtain ⟨δ, hδ, hlt_δ⟩ := hball
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hs₀_nn : 0 ≤ s₀ := hmem.1
    have hs1_nn : 0 ≤ s₀ + δ / 2 := by linarith
    have hs1 : s₀ + δ / 2 ∈ S :=
      ⟨hs1_nn, (hlt_δ (s₀ + δ / 2) hs1_nn
        (by rw [show s₀ + δ / 2 - s₀ = δ / 2 by ring, abs_of_pos hδ2]; linarith)).le⟩
    have hle : sSup S + δ / 2 ≤ sSup S := le_csSup hS_bdd hs1
    linarith
  have hinv_eq : oscInv ε a r = sSup S := by
    simp [oscInv, hrpos.not_ge, S]
  rw [hinv_eq]
  constructor
  · intro hlt
    rw [← hsup_eq]
    exact hmono hsup_ge ht.le hlt
  · intro hlt
    rw [← hsup_eq] at hlt
    by_contra hge
    push Not at hge
    have : oscRadius ε a t ≤ oscRadius ε a (sSup S) := by
      rcases hge.eq_or_lt with heq | hgt
      · rw [heq]
      · exact (hmono ht.le hsup_ge hgt).le
    linarith

private lemma oscInv_eq_zero_iff {ε a r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ha : |a| ≤ 1)
    (hr : 0 ≤ r) : oscInv ε a r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr0
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hlt := (oscInv_lt_iff hε hε' ha hr (t := r / 2) (half_pos hrpos)).mp
      (by rw [h]; exact half_pos hrpos)
    have hup := (oscRadius_bounds hε ha (half_pos hrpos).le).2
    nlinarith
  · intro h; simp [oscInv, h]

/-- **Section 2, Remark 2** (lines 363--385): There exists a volume-regular generalized distance
`h` on `(ℝ^k, vol)` (for `k ≥ 1`) whose volume ratio `δ_t(x, y) = Φ(x, t) / Φ(y, t)` fails to
converge as `t → 0⁺` whenever the spatial oscillation amplitudes satisfy `A x ≠ A y`. -/
theorem oscillating_volumeRatio_nonconvergent (k : ℕ) (hk : 1 ≤ k) :
    ∃ (h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
      (δ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin k)) (A : EuclideanSpace ℝ (Fin k) → ℝ),
      Measurable (Function.uncurry h) ∧
      IsVolumeRegular volume h δ ξ ∧
      (∃ x y : EuclideanSpace ℝ (Fin k), A x ≠ A y) ∧
      ∀ x y : EuclideanSpace ℝ (Fin k), A x ≠ A y →
        ¬ ∃ L : ℝ, Tendsto (fun t ↦ volumeRatio volume h x y t) (𝓝[>] 0) (𝓝 L) := by
  classical
  let ε : ℝ := 1 / 4
  have hε_eq : ε = 1 / 4 := rfl
  let A : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ if x = 0 then 1 else 0
  let h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ :=
    fun x y ↦ oscInv ε (A x) (dist x y)
  have hε0 : (0 : ℝ) ≤ ε := by norm_num [hε_eq]
  have hε4 : ε ≤ 1 / 4 := by norm_num [hε_eq]
  have hA : ∀ x : EuclideanSpace ℝ (Fin k), |A x| ≤ 1 := fun x ↦ by
    dsimp [A]; split_ifs <;> norm_num
  have hgd : IsGenDist h := by
    refine ⟨fun x y ↦ oscInv_nonneg hε0 hε4 (hA x), fun x y ↦ ?_⟩
    rw [show h x y = oscInv ε (A x) (dist x y) from rfl,
      oscInv_eq_zero_iff hε0 hε4 (hA x) dist_nonneg, dist_eq_zero]
  have hball_eq : ∀ (x : EuclideanSpace ℝ (Fin k)) {t : ℝ}, 0 < t →
      hBall h x t = Metric.ball x (oscRadius ε (A x) t) :=
    fun x t ht ↦ by
      ext y
      simp only [mem_hBall, Metric.mem_ball, dist_comm y x]
      exact oscInv_lt_iff hε0 hε4 (hA x) dist_nonneg ht
  have hmeas_h : Measurable (Function.uncurry h) := by
    have ha0 : |(0 : ℝ)| ≤ 1 := by norm_num
    have ha1 : |(1 : ℝ)| ≤ 1 := by norm_num
    have hcont0 : Continuous (fun r : ℝ ↦ oscInv ε 0 r) := by
      have h0 : ∀ r : ℝ, oscInv ε 0 r = max r 0 := fun r ↦ by
        by_cases hr : r ≤ 0
        · simp [oscInv, hr]
        · have hrpos : 0 < r := not_le.mp hr
          rw [max_eq_left hrpos.le]
          simp only [oscInv, hrpos.not_ge, ↓reduceIte]
          let S0 : Set ℝ := {s : ℝ | 0 ≤ s ∧ oscRadius ε 0 s ≤ r}
          have hS0_ne : S0.Nonempty := ⟨0, le_rfl, by simp [oscRadius_nonpos, hrpos.le]⟩
          have hS0_bdd : BddAbove S0 :=
            ⟨2 * r, fun s ⟨hs0, hsr⟩ ↦ by
              have hlo := (oscRadius_bounds hε0 ha0 hs0).1
              norm_num [ε] at hlo
              linarith⟩
          change sSup S0 = r
          refine le_antisymm ?_ ?_
          · refine csSup_le hS0_ne fun s ⟨hs0, hsr⟩ ↦ ?_
            by_cases hspos : s = 0
            · subst hspos; exact hrpos.le
            · have := oscRadius_pos_apply ε 0 s (lt_of_le_of_ne hs0 (Ne.symm hspos))
              simp at this
              simpa [this] using hsr
          · exact le_csSup hS0_bdd ⟨hrpos.le, by rw [oscRadius_pos_apply ε 0 r hrpos]; simp⟩
      have heq : (fun r : ℝ ↦ oscInv ε 0 r) = fun r ↦ max r 0 := funext h0
      rw [heq]; exact continuous_id.max continuous_const
    have hmono1 : Monotone (fun r : ℝ ↦ oscInv ε 1 r) := by
      intro r₁ r₂ h12
      by_cases hr₁ : r₁ ≤ 0
      · calc oscInv ε 1 r₁ = 0 := by simp [oscInv, hr₁]
          _ ≤ oscInv ε 1 r₂ := oscInv_nonneg hε0 hε4 ha1
      · have hr₁_pos : 0 < r₁ := not_le.mp hr₁
        have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos h12
        simp only [oscInv, hr₁_pos.not_ge, hr₂_pos.not_ge, ↓reduceIte]
        have hS2_bdd : BddAbove {t : ℝ | 0 ≤ t ∧ oscRadius ε 1 t ≤ r₂} :=
          ⟨2 * r₂, fun s ⟨hs0, hsr⟩ ↦ by
            have hlo := (oscRadius_bounds hε0 ha1 hs0).1
            norm_num [ε] at hlo
            linarith⟩
        refine csSup_le_csSup hS2_bdd
          ⟨0, le_rfl, by simp [oscRadius_nonpos, hr₁_pos.le]⟩ fun s ⟨hs0, hsr⟩ ↦
          ⟨hs0, hsr.trans h12⟩
    have hmeas1 : Measurable (fun r : ℝ ↦ oscInv ε 1 r) := hmono1.measurable
    have hmeas_dist : Measurable (fun p : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin k) ↦ dist p.1 p.2) := continuous_dist.measurable
    have hfun_eq : Function.uncurry h = fun p : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin k) ↦
        if p.1 = 0 then oscInv ε 1 (dist p.1 p.2) else oscInv ε 0 (dist p.1 p.2) := by
      ext ⟨x, y⟩
      dsimp only [Function.uncurry_apply_pair, h, A]
      split_ifs <;> rfl
    rw [hfun_eq]
    refine Measurable.ite
      (measurable_fst (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin k))))
      (hmeas1.comp hmeas_dist) (hcont0.measurable.comp hmeas_dist)
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact ⟨⟨EuclideanSpace.single i 0, EuclideanSpace.single i 1, fun heq ↦ by
      have h01 := congrFun (congrArg WithLp.ofLp heq) i
      simp at h01⟩⟩
  have hω_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := by
    have hbpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin k))) (Metric.ball 0 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hbfin : (volume : Measure (EuclideanSpace ℝ (Fin k))) (Metric.ball 0 1) < ⊤ :=
      Metric.isBounded_ball.measure_lt_top
    exact ENNReal.toReal_pos hbpos.ne' hbfin.ne
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k :=
    finrank_euclideanSpace_fin
  have hvol_eq : ∀ (x : EuclideanSpace ℝ (Fin k)) {t : ℝ}, 0 < t →
      volume (hBall h x t) =
        ENNReal.ofReal ((oscRadius ε (A x) t) ^ k) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
      hBallVolume volume h x t =
        (oscRadius ε (A x) t) ^ k *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := by
    intro x t ht
    have hrad_pos : 0 < oscRadius ε (A x) t := by
      have hlo := (oscRadius_bounds hε0 (hA x) ht.le).1
      norm_num [ε] at hlo
      linarith
    have hm : volume (hBall h x t) =
        ENNReal.ofReal ((oscRadius ε (A x) t) ^ k) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
      rw [hball_eq x ht, Measure.addHaar_ball_of_pos volume x hrad_pos, hfinrank]
    refine ⟨hm, ?_⟩
    rw [hBallVolume_def, hm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrad_pos.le k)]
  have hreg : IsVolumeRegular volume h (fun _ _ ↦ 1) (0 : EuclideanSpace ℝ (Fin k)) := by
    rw [isVolumeRegular_iff]
    refine ⟨hgd, 1, (3 / 5 : ℝ) ^ k, (5 / 3 : ℝ) ^ k, zero_lt_one, by positivity, by positivity,
      fun x t _ ↦ (hmeas_h.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio,
      ?_, ?_⟩
    · intro t ht
      have hrad_pos : 0 < oscRadius ε (A (0 : EuclideanSpace ℝ (Fin k))) t := by
        have hlo := (oscRadius_bounds hε0 (hA 0) ht.1.le).1
        dsimp only [ε] at hlo ⊢
        linarith [ht.1]
      rw [(hvol_eq 0 ht.1).1]
      exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hrad_pos k)).ne'
        (Metric.measure_ball_pos volume 0 zero_lt_one).ne',
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top⟩
    · filter_upwards with x
      refine ⟨?_, zero_lt_one, fun t ht ↦ ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ ((5 / 4 : ℝ) * t) ^ k *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal)
            (𝓝[>] 0) (𝓝 0) := by
          have hk0 : k ≠ 0 := by omega
          simpa [zero_pow hk0] using
            ((((continuous_id.const_mul (5 / 4 : ℝ)).pow k).mul_const
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal).tendsto
              (0 : ℝ)).mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t _
          exact hBallVolume_nonneg volume h x t
        · filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
          rw [(hvol_eq x htpos).2]
          have hhi := (oscRadius_bounds hε0 (hA x) htpos.le).2
          have hrad_nn : 0 ≤ oscRadius ε (A x) t := by
            have hlo := (oscRadius_bounds hε0 (hA x) htpos.le).1
            dsimp only [ε] at hlo ⊢
            linarith
          gcongr
          dsimp only [ε] at hhi ⊢
          linarith
      · obtain ⟨hm, hrv⟩ := hvol_eq x ht.1
        obtain ⟨_, hrv0⟩ := hvol_eq 0 ht.1
        have hradx_lo : (3 / 4 : ℝ) * t ≤ oscRadius ε (A x) t := by
          have := (oscRadius_bounds hε0 (hA x) ht.1.le).1; dsimp only [ε] at this ⊢; linarith
        have hradx_hi : oscRadius ε (A x) t ≤ (5 / 4 : ℝ) * t := by
          have := (oscRadius_bounds hε0 (hA x) ht.1.le).2; dsimp only [ε] at this ⊢; linarith
        have hrad0_lo : (3 / 4 : ℝ) * t ≤ oscRadius ε (A 0) t := by
          have := (oscRadius_bounds hε0 (hA 0) ht.1.le).1; dsimp only [ε] at this ⊢; linarith
        have hrad0_hi : oscRadius ε (A 0) t ≤ (5 / 4 : ℝ) * t := by
          have := (oscRadius_bounds hε0 (hA 0) ht.1.le).2; dsimp only [ε] at this ⊢; linarith
        have hradx_pos : 0 < oscRadius ε (A x) t := by linarith [ht.1]
        have hrad0_pos : 0 < oscRadius ε (A 0) t := by linarith [ht.1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hm]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hradx_pos k)).ne'
            (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        · rw [hm]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top
        · rw [volumeRatio_def, hrv, hrv0, mul_div_mul_right _ _ hω_pos.ne', ← div_pow, mul_one]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          rw [le_div_iff₀ hrad0_pos]
          nlinarith
        · rw [volumeRatio_def, hrv, hrv0, mul_div_mul_right _ _ hω_pos.ne', ← div_pow, mul_one]
          refine pow_le_pow_left₀ (div_nonneg hradx_pos.le hrad0_pos.le) ?_ k
          rw [div_le_iff₀ hrad0_pos]
          nlinarith
  have hA_ne : ∃ x y : EuclideanSpace ℝ (Fin k), A x ≠ A y := by
    let y₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
      have hcoord := congrFun (congrArg WithLp.ofLp h0) ⟨0, hk⟩
      simp [y₀] at hcoord
    refine ⟨0, y₀, ?_⟩
    simp [A, hy₀_ne]
  refine ⟨h, fun _ _ ↦ 1, (0 : EuclideanSpace ℝ (Fin k)), A, hmeas_h, hreg, hA_ne,
    fun x y hxy ⟨L, hL⟩ ↦ ?_⟩
  let tSeq : ℕ → ℝ := fun m ↦ Real.exp (-(2 * Real.pi * (m : ℝ) + Real.pi / 2))
  let sSeq : ℕ → ℝ := fun m ↦ Real.exp (-(2 * Real.pi * (m : ℝ) + 3 * Real.pi / 2))
  have ht_pos : ∀ m : ℕ, 0 < tSeq m := fun m ↦ Real.exp_pos _
  have hs_pos : ∀ m : ℕ, 0 < sSeq m := fun m ↦ Real.exp_pos _
  have ht_tend : Tendsto tSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall ht_pos⟩
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ?_)
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
      tendsto_const_nhds
  have hs_tend : Tendsto sSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hs_pos⟩
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ?_)
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
      tendsto_const_nhds
  have hsin_t : ∀ m : ℕ, Real.sin (Real.log (1 / tSeq m)) = 1 := fun m ↦ by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg,
      show 2 * Real.pi * (m : ℝ) + Real.pi / 2 = Real.pi / 2 + (m : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_s : ∀ m : ℕ, Real.sin (Real.log (1 / sSeq m)) = -1 := fun m ↦ by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg,
      show 2 * Real.pi * (m : ℝ) + 3 * Real.pi / 2 =
        (Real.pi + Real.pi / 2) + (m : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add]
    simp
  have hval_t : ∀ m : ℕ, volumeRatio volume h x y (tSeq m) =
      ((1 + ε * A x) / (1 + ε * A y)) ^ k := fun m ↦ by
    rw [volumeRatio_def, (hvol_eq x (ht_pos m)).2, (hvol_eq y (ht_pos m)).2,
      oscRadius_pos_apply _ _ _ (ht_pos m), oscRadius_pos_apply _ _ _ (ht_pos m), hsin_t m,
      mul_div_mul_right _ _ hω_pos.ne', ← div_pow, mul_div_mul_left _ _ (ht_pos m).ne']
    simp only [mul_one]
  have hval_s : ∀ m : ℕ, volumeRatio volume h x y (sSeq m) =
      ((1 - ε * A x) / (1 - ε * A y)) ^ k := fun m ↦ by
    rw [volumeRatio_def, (hvol_eq x (hs_pos m)).2, (hvol_eq y (hs_pos m)).2,
      oscRadius_pos_apply _ _ _ (hs_pos m), oscRadius_pos_apply _ _ _ (hs_pos m), hsin_s m,
      mul_div_mul_right _ _ hω_pos.ne', ← div_pow, mul_div_mul_left _ _ (hs_pos m).ne']
    simp only [mul_neg_one, ← sub_eq_add_neg]
  have hL_t : L = ((1 + ε * A x) / (1 + ε * A y)) ^ k :=
    tendsto_nhds_unique (hL.comp ht_tend)
      (tendsto_const_nhds.congr (fun m ↦ (hval_t m).symm))
  have hL_s : L = ((1 - ε * A x) / (1 - ε * A y)) ^ k :=
    tendsto_nhds_unique (hL.comp hs_tend)
      (tendsto_const_nhds.congr (fun m ↦ (hval_s m).symm))
  have hpow_eq : ((1 + ε * A x) / (1 + ε * A y)) ^ k = ((1 - ε * A x) / (1 - ε * A y)) ^ k :=
    hL_t.symm.trans hL_s
  have h1p : 0 < (1 + ε * A x) / (1 + ε * A y) := by
    dsimp only [ε]
    exact div_pos (by linarith [(abs_le.mp (hA x)).1]) (by linarith [(abs_le.mp (hA y)).1])
  have h1m : 0 < (1 - ε * A x) / (1 - ε * A y) := by
    dsimp only [ε]
    exact div_pos (by linarith [(abs_le.mp (hA x)).2]) (by linarith [(abs_le.mp (hA y)).2])
  have hbase_eq : (1 + ε * A x) / (1 + ε * A y) = (1 - ε * A x) / (1 - ε * A y) :=
    (pow_left_inj₀ h1p.le h1m.le (by omega)).mp hpow_eq
  have hcross : (1 + ε * A x) * (1 - ε * A y) = (1 - ε * A x) * (1 + ε * A y) := by
    have hy1 : 1 + ε * A y ≠ 0 := by dsimp only [ε]; linarith [(abs_le.mp (hA y)).1]
    have hy2 : 1 - ε * A y ≠ 0 := by dsimp only [ε]; linarith [(abs_le.mp (hA y)).2]
    exact (div_eq_div_iff hy1 hy2).mp hbase_eq
  apply hxy
  have hdiff : 2 * ε * (A x - A y) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h2e | hsub
  · norm_num [ε] at h2e
  · exact sub_eq_zero.mp hsub

end OscillatingRatioRemark

end Papers.arxiv_2511_04870
