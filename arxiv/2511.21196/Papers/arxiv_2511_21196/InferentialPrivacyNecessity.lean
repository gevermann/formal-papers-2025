/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.InferentialPrivacy
public import Papers.arxiv_2511_21196.ChoquetSelection

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Necessity and Full Frontier Characterization of Proposition 2 (Inferential Privacy)

This module formalizes the necessity direction and full frontier characterization of Proposition 2
(`\label{prp:ip-froniter}`) from Section 4.1 (`pcs.tex`, lines 491–498) and Appendix Section A.2
(`pcs.tex`, lines 716–778) of Zhang Xu and Wei Zhao, *Privacy-Constrained Signals*
(`arXiv:2511.21196v1`):

- `exists_dichotomyPosterior_of_extremePoint`: for `ε > 0` and any non-degenerate prior `μ₀^θ`,
  every extreme point `ν ∈ exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε)` is a
  two-level dichotomy posterior `dichotomyPosterior μ₀θ ε hE` for some measurable event `E` with
  `0 < μ₀^θ(E) < 1`.
- `isCompact_inferentialPrivacyPosteriorSet`: on a Polish Borel space `Θ`, the `ε`-inferential
  privacy posterior set `ℐ = inferentialPrivacyPosteriorSet μ₀θ ε` is compact in the weak
  topology on `ProbabilityMeasure Θ`.
- `mem_frontier_exPostPermissibleSet_inferentialPrivacy_iff`: full frontier equivalence
  `γ ∈ \overline{𝒫}_ℐ ↔ γ(dichotomyPosteriorSet μ₀θ ε) = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BigOperators

namespace Papers.arxiv_2511_21196

section InferentialPrivacyNecessity

private lemma not_extremePoint_of_strict_gap_on_event {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ ν : ProbabilityMeasure Θ} {ε M_sup c_lo c_hi : ℝ}
    (hε : 0 < ε) (hM_pos : 0 < M_sup)
    (hc_lo : Real.exp (-ε) * M_sup < c_lo) (hc_hi : c_hi < M_sup) (hc_le : c_lo ≤ c_hi)
    (hν : ν ∈ inferentialPrivacyPosteriorSet μ₀θ ε)
    (h_global : ∀ᵐ θ ∂(μ₀θ : Measure Θ),
      ((ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ) θ).toReal ∈
        Set.Icc (Real.exp (-ε) * M_sup) M_sup)
    {F : Set Θ} (hF : MeasurableSet F)
    (hF_pos : 0 < (μ₀θ : Measure Θ) F) (hF_lt1 : (μ₀θ : Measure Θ) F < 1)
    (hF_bounds : ∀ᵐ θ ∂(μ₀θ : Measure Θ), θ ∈ F →
      ((ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ) θ).toReal ∈ Set.Icc c_lo c_hi) :
    ν ∉ exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε) := by
  intro hext
  have _ := hε
  have hac : (ν : Measure Θ) ≪ (μ₀θ : Measure Θ) := hν.absolutelyContinuous
  let f : Θ → ℝ≥0∞ := (ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ)
  have hf_lt_top : ∀ᵐ θ ∂(μ₀θ : Measure Θ), f θ < ⊤ := Measure.rnDeriv_lt_top _ _
  have hc_lo_pos : 0 < c_lo :=
    lt_trans (mul_pos (Real.exp_pos (-ε)) hM_pos) hc_lo
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo_pos hc_le
  have hνF_pos : 0 < (ν : Measure Θ) F :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos (-ε))).ne' hF_pos.ne')
      (hν.exp_neg_mul_le hF)
  have hFc_pos : 0 < (μ₀θ : Measure Θ) Fᶜ := by
    rw [prob_compl_eq_one_sub (μ := (μ₀θ : Measure Θ)) hF]
    exact tsub_pos_of_lt hF_lt1
  have hνFc_pos : 0 < (ν : Measure Θ) Fᶜ :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos (-ε))).ne' hFc_pos.ne')
      (hν.exp_neg_mul_le hF.compl)
  have hνF_lt1 : (ν : Measure Θ) F < 1 := by
    have hsum : (ν : Measure Θ) F + (ν : Measure Θ) Fᶜ = 1 :=
      (measure_add_measure_compl hF).trans measure_univ
    rw [← hsum]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hνFc_pos.ne'
  let pF : ℝ := (ν : Measure Θ).real F
  have hpF_pos : 0 < pF := ENNReal.toReal_pos hνF_pos.ne' (measure_ne_top _ _)
  have hpF_lt1 : pF < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top hνF_lt1
    change ((ν : Measure Θ) F).toReal < 1
    simpa using h
  have h_gap1 : 0 < M_sup / c_hi - 1 := by
    rw [sub_pos, one_lt_div hc_hi_pos]
    exact hc_hi
  have h_gap2 : 0 < 1 - (Real.exp (-ε) * M_sup) / c_lo := by
    rw [sub_pos, div_lt_one hc_lo_pos]
    exact hc_lo
  set δ : ℝ := min (1 / 2) (min (M_sup / c_hi - 1) (1 - (Real.exp (-ε) * M_sup) / c_lo))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min h_gap1 h_gap2)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ_le_half (by norm_num)
  have h1_plus_δ : (1 + δ) * c_hi ≤ M_sup := by
    have hle : δ ≤ M_sup / c_hi - 1 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : 1 + δ ≤ M_sup / c_hi := by linarith
    exact (le_div_iff₀ hc_hi_pos).mp h1
  have h1_minus_δ : Real.exp (-ε) * M_sup ≤ (1 - δ) * c_lo := by
    have hle : δ ≤ 1 - (Real.exp (-ε) * M_sup) / c_lo :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : (Real.exp (-ε) * M_sup) / c_lo ≤ 1 - δ := by linarith
    exact (div_le_iff₀ hc_lo_pos).mp h1
  let Z₁ : ℝ := 1 + δ * pF
  let Z₂ : ℝ := 1 - δ * pF
  have hZ₁_pos : 0 < Z₁ := by
    dsimp only [Z₁]
    nlinarith
  have hZ₂_pos : 0 < Z₂ := by
    dsimp only [Z₂]
    nlinarith
  have hνF_eq : (ν : Measure Θ) F = ENNReal.ofReal pF :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hνFc_eq : (ν : Measure Θ) Fᶜ = ENNReal.ofReal (1 - pF) := by
    rw [prob_compl_eq_one_sub (μ := (ν : Measure Θ)) hF, hνF_eq,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpF_pos.le]
  let m₁ : Measure Θ := ENNReal.ofReal (1 / Z₁) •
    (ENNReal.ofReal (1 + δ) • (ν : Measure Θ).restrict F + (ν : Measure Θ).restrict Fᶜ)
  let m₂ : Measure Θ := ENNReal.ofReal (1 / Z₂) •
    (ENNReal.ofReal (1 - δ) • (ν : Measure Θ).restrict F + (ν : Measure Θ).restrict Fᶜ)
  have hm₁_prob : IsProbabilityMeasure m₁ := by
    refine ⟨?_⟩
    simp only [m₁, smul_apply, add_apply, Measure.restrict_apply_univ, smul_eq_mul,
      hνF_eq, hνFc_eq]
    rw [← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hpF_pos.le) (sub_nonneg.mpr hpF_lt1.le),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₁_pos.le)]
    have h_one : (1 / Z₁) * ((1 + δ) * pF + (1 - pF)) = 1 := by
      dsimp only [Z₁] at hZ₁_pos ⊢
      field_simp [hZ₁_pos.ne']
      ring
    rw [h_one, ENNReal.ofReal_one]
  have hm₂_prob : IsProbabilityMeasure m₂ := by
    refine ⟨?_⟩
    simp only [m₂, smul_apply, add_apply, Measure.restrict_apply_univ, smul_eq_mul,
      hνF_eq, hνFc_eq]
    rw [← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hpF_pos.le) (sub_nonneg.mpr hpF_lt1.le),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₂_pos.le)]
    have h_one : (1 / Z₂) * ((1 - δ) * pF + (1 - pF)) = 1 := by
      dsimp only [Z₂] at hZ₂_pos ⊢
      field_simp [hZ₂_pos.ne']
      ring
    rw [h_one, ENNReal.ofReal_one]
  let ν₁ : ProbabilityMeasure Θ := ⟨m₁, hm₁_prob⟩
  let ν₂ : ProbabilityMeasure Θ := ⟨m₂, hm₂_prob⟩
  have hν_global_bounds : ∀ {B : Set Θ}, MeasurableSet B →
      ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B ≤ (ν : Measure Θ) B ∧
      (ν : Measure Θ) B ≤ ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := by
    intro B hB
    refine ⟨?_, ?_⟩
    · rw [← Measure.setLIntegral_rnDeriv hac B]
      have h_const : ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-ε) * M_sup) ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B := setLIntegral_const B _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB ?_
      filter_upwards [h_global, hf_lt_top] with θ hθ hfin _
      change (f θ).toReal ∈ _ at hθ
      change ENNReal.ofReal _ ≤ f θ
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal hθ.1
    · rw [← Measure.setLIntegral_rnDeriv hac B]
      have h_const : ∫⁻ _ in B, ENNReal.ofReal M_sup ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := setLIntegral_const B _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB ?_
      filter_upwards [h_global, hf_lt_top] with θ hθ hfin _
      change (f θ).toReal ∈ _ at hθ
      change f θ ≤ ENNReal.ofReal _
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal hθ.2
  have hν_F_bounds : ∀ {B : Set Θ}, MeasurableSet B → B ⊆ F →
      ENNReal.ofReal c_lo * (μ₀θ : Measure Θ) B ≤ (ν : Measure Θ) B ∧
      (ν : Measure Θ) B ≤ ENNReal.ofReal c_hi * (μ₀θ : Measure Θ) B := by
    intro B hB hBF
    refine ⟨?_, ?_⟩
    · rw [← Measure.setLIntegral_rnDeriv hac B]
      have h_const : ∫⁻ _ in B, ENNReal.ofReal c_lo ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal c_lo * (μ₀θ : Measure Θ) B := setLIntegral_const B _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB ?_
      filter_upwards [hF_bounds, hf_lt_top] with θ hθ hfin hθB
      have h1 := (hθ (hBF hθB)).1
      change ENNReal.ofReal _ ≤ f θ
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [← Measure.setLIntegral_rnDeriv hac B]
      have h_const : ∫⁻ _ in B, ENNReal.ofReal c_hi ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal c_hi * (μ₀θ : Measure Θ) B := setLIntegral_const B _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB ?_
      filter_upwards [hF_bounds, hf_lt_top] with θ hθ hfin hθB
      have h2 := (hθ (hBF hθB)).2
      change f θ ≤ ENNReal.ofReal _
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal h2
  have h_ip_of_band : ∀ {c : ℝ} {m : Measure Θ} (hc_nonneg : 0 ≤ c),
      (∀ B : Set Θ, MeasurableSet B →
        ENNReal.ofReal (c * (Real.exp (-ε) * M_sup)) * (μ₀θ : Measure Θ) B ≤ m B ∧
        m B ≤ ENNReal.ofReal (c * M_sup) * (μ₀θ : Measure Θ) B) →
      ∀ B₁ B₂ : Set Θ, MeasurableSet B₁ → MeasurableSet B₂ →
        m B₁ * (μ₀θ : Measure Θ) B₂ ≤
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * m B₂) := by
    intro c m _ hm B₁ B₂ hB₁ hB₂
    have h1 := (hm B₁ hB₁).2
    have h2 := (hm B₂ hB₂).1
    have h_scale : ENNReal.ofReal (c * M_sup) =
        ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (c * (Real.exp (-ε) * M_sup)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      calc c * M_sup
          = (Real.exp ε * Real.exp (-ε)) * (c * M_sup) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp ε * (c * (Real.exp (-ε) * M_sup)) := by ring
    calc m B₁ * (μ₀θ : Measure Θ) B₂
        ≤ (ENNReal.ofReal (c * M_sup) * (μ₀θ : Measure Θ) B₁) * (μ₀θ : Measure Θ) B₂ := by
          gcongr
      _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
            (ENNReal.ofReal (c * (Real.exp (-ε) * M_sup)) * (μ₀θ : Measure Θ) B₂)) := by
          rw [h_scale]
          ring
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * m B₂) := by
          gcongr
  have hν₁_mem : ν₁ ∈ inferentialPrivacyPosteriorSet μ₀θ ε := by
    refine h_ip_of_band (div_nonneg zero_le_one hZ₁_pos.le) fun B hB ↦ ?_
    have hm₁_eval : (ν₁ : Measure Θ) B = ENNReal.ofReal (1 / Z₁) *
        (ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F)) := by
      change m₁ B = _
      simp only [m₁, smul_apply, add_apply, Measure.restrict_apply hB, smul_eq_mul, Set.sdiff_eq]
    rw [hm₁_eval]
    refine ⟨?_, ?_⟩
    · have h1 := (hν_global_bounds (hB.inter hF)).1
      have h2 := (hν_global_bounds (hB.diff hF)).1
      have h_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have h_inner : ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B ≤
          ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := by
        calc ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B
            = ENNReal.ofReal (Real.exp (-ε) * M_sup) *
                ((μ₀θ : Measure Θ) (B ∩ F) + (μ₀θ : Measure Θ) (B \ F)) := by
              rw [measure_inter_add_sdiff B hF]
          _ = ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B \ F) := by ring
          _ ≤ (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := add_le_add h1 h2
          _ ≤ ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) :=
              add_le_add (le_mul_of_one_le_left zero_le h_ge1) le_rfl
      rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₁_pos.le), mul_assoc]
      gcongr
    · have h1 := (hν_F_bounds (hB.inter hF) Set.inter_subset_right).2
      have h2 := (hν_global_bounds (hB.diff hF)).2
      have h_inner : ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) ≤
          ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := by
        calc ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F)
            ≤ ENNReal.ofReal (1 + δ) * (ENNReal.ofReal c_hi * (μ₀θ : Measure Θ) (B ∩ F)) +
                ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B \ F) := by gcongr
          _ = ENNReal.ofReal ((1 + δ) * c_hi) * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B \ F) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
          _ ≤ ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B \ F) := by
              have hle_m : ENNReal.ofReal ((1 + δ) * c_hi) ≤ ENNReal.ofReal M_sup :=
                ENNReal.ofReal_le_ofReal h1_plus_δ
              gcongr
          _ = ENNReal.ofReal M_sup * ((μ₀θ : Measure Θ) (B ∩ F) + (μ₀θ : Measure Θ) (B \ F)) := by
              ring
          _ = ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := by
              rw [measure_inter_add_sdiff B hF]
      rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₁_pos.le), mul_assoc]
      gcongr
  have hν₂_mem : ν₂ ∈ inferentialPrivacyPosteriorSet μ₀θ ε := by
    refine h_ip_of_band (div_nonneg zero_le_one hZ₂_pos.le) fun B hB ↦ ?_
    have hm₂_eval : (ν₂ : Measure Θ) B = ENNReal.ofReal (1 / Z₂) *
        (ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F)) := by
      change m₂ B = _
      simp only [m₂, smul_apply, add_apply, Measure.restrict_apply hB, smul_eq_mul, Set.sdiff_eq]
    rw [hm₂_eval]
    refine ⟨?_, ?_⟩
    · have h1 := (hν_F_bounds (hB.inter hF) Set.inter_subset_right).1
      have h2 := (hν_global_bounds (hB.diff hF)).1
      have h_inner : ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B ≤
          ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := by
        calc ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) B
            = ENNReal.ofReal (Real.exp (-ε) * M_sup) *
                ((μ₀θ : Measure Θ) (B ∩ F) + (μ₀θ : Measure Θ) (B \ F)) := by
              rw [measure_inter_add_sdiff B hF]
          _ = ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B \ F) := by ring
          _ ≤ ENNReal.ofReal ((1 - δ) * c_lo) * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B \ F) := by
              have hle_m : ENNReal.ofReal (Real.exp (-ε) * M_sup) ≤
                  ENNReal.ofReal ((1 - δ) * c_lo) :=
                ENNReal.ofReal_le_ofReal h1_minus_δ
              gcongr
          _ = ENNReal.ofReal (1 - δ) * (ENNReal.ofReal c_lo * (μ₀θ : Measure Θ) (B ∩ F)) +
                ENNReal.ofReal (Real.exp (-ε) * M_sup) * (μ₀θ : Measure Θ) (B \ F) := by
              rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
          _ ≤ ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := by
              gcongr
      rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₂_pos.le), mul_assoc]
      gcongr
    · have h1 := (hν_global_bounds (hB.inter hF)).2
      have h2 := (hν_global_bounds (hB.diff hF)).2
      have h_le1 : ENNReal.ofReal (1 - δ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
      have h_inner : ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) ≤
          ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := by
        calc ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F)
            ≤ 1 * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := by gcongr
          _ = (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B \ F) := by rw [one_mul]
          _ ≤ ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B ∩ F) +
                ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) (B \ F) := add_le_add h1 h2
          _ = ENNReal.ofReal M_sup * ((μ₀θ : Measure Θ) (B ∩ F) + (μ₀θ : Measure Θ) (B \ F)) := by
              ring
          _ = ENNReal.ofReal M_sup * (μ₀θ : Measure Θ) B := by
              rw [measure_inter_add_sdiff B hF]
      rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₂_pos.le), mul_assoc]
      gcongr
  let α : ℝ := Z₁ / 2
  have hα0 : 0 < α := by
    dsimp only [α]
    linarith
  have h1α : 1 - α = Z₂ / 2 := by
    dsimp only [α, Z₁, Z₂]
    ring
  have hα1 : α < 1 := by
    rw [← sub_pos, h1α]
    linarith
  have h_comb : (ν : Measure Θ) =
      ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) := by
    have h_w1 : ENNReal.ofReal α * ENNReal.ofReal (1 / Z₁) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul hα0.le]
      congr 1
      dsimp only [α]
      field_simp [hZ₁_pos.ne']
    have h_w2 : ENNReal.ofReal (1 - α) * ENNReal.ofReal (1 / Z₂) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le)]
      congr 1
      rw [h1α]
      field_simp [hZ₂_pos.ne']
    ext B hB
    have h1_coe : (ν₁ : Measure Θ) = m₁ := rfl
    have h2_coe : (ν₂ : Measure Θ) = m₂ := rfl
    rw [add_apply, smul_apply, smul_apply, h1_coe, h2_coe]
    simp only [m₁, m₂, smul_apply, add_apply, Measure.restrict_apply hB, smul_eq_mul,
      ← mul_assoc, h_w1, h_w2]
    calc (ν : Measure Θ) B
        = (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B ∩ Fᶜ) := by
          rw [← Set.sdiff_eq, measure_inter_add_sdiff B hF]
      _ = ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B ∩ Fᶜ)) +
          ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B ∩ Fᶜ)) := by
          have h_half_sum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
          have h_δ_sum : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 + δ) +
              ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - δ) = 1 := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (by linarith))
                (mul_nonneg (by norm_num) (by linarith))]
            have : (1 / 2 : ℝ) * (1 + δ) + (1 / 2 : ℝ) * (1 - δ) = 1 := by ring
            rw [this, ENNReal.ofReal_one]
          calc (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B ∩ Fᶜ)
              = 1 * (ν : Measure Θ) (B ∩ F) + 1 * (ν : Measure Θ) (B ∩ Fᶜ) := by
                rw [one_mul, one_mul]
            _ = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 + δ) +
                  ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - δ)) * (ν : Measure Θ) (B ∩ F) +
                (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * (ν : Measure Θ) (B ∩ Fᶜ) := by
                rw [h_δ_sum, h_half_sum]
            _ = ENNReal.ofReal (1 / 2) *
                  (ENNReal.ofReal (1 + δ) * (ν : Measure Θ) (B ∩ F) + (ν : Measure Θ) (B ∩ Fᶜ)) +
                ENNReal.ofReal (1 / 2) *
                  (ENNReal.ofReal (1 - δ) * (ν : Measure Θ) (B ∩ F) +
                    (ν : Measure Θ) (B ∩ Fᶜ)) := by
                ring
  have hν₁_eq : ν₁ = ν := (hext.2 ν₁ hν₁_mem ν₂ hν₂_mem α hα0 hα1 h_comb).1
  have hF_eq := congrArg (fun m : Measure Θ ↦ m F) (congrArg Subtype.val hν₁_eq)
  change m₁ F = (ν : Measure Θ) F at hF_eq
  simp only [m₁, smul_apply, add_apply, Measure.restrict_apply hF, Set.inter_self,
    Set.inter_compl_self, measure_empty, add_zero, smul_eq_mul, ← mul_assoc, hνF_eq] at hF_eq
  rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hZ₁_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_one hZ₁_pos.le) (by linarith))] at hF_eq
  have h_real_F := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (mul_nonneg (div_nonneg zero_le_one hZ₁_pos.le) (by linarith)) hpF_pos.le)
    hpF_pos.le).mp hF_eq
  have h_mul_Z₁ : ((1 / Z₁) * (1 + δ) * pF) * Z₁ = pF * Z₁ := congrArg (· * Z₁) h_real_F
  have h_cancel_Z₁ : (1 + δ) * pF = pF * Z₁ := by
    calc (1 + δ) * pF
        = ((1 / Z₁) * (1 + δ) * pF) * Z₁ := by field_simp [hZ₁_pos.ne']
      _ = pF * Z₁ := h_mul_Z₁
  dsimp only [Z₁] at h_cancel_Z₁
  nlinarith [mul_pos hδ_pos hpF_pos]

/-- **Proposition 2 (`\label{prp:ip-froniter}`, Necessity)**: for `ε > 0` and any non-degenerate
prior `μ₀^θ` (possessing a measurable event `E₀` with `0 < μ₀^θ(E₀) < 1`), every extreme point
`ν ∈ exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε)` is a two-level dichotomy
posterior `dichotomyPosterior μ₀θ ε hE` for some measurable event `E` with `0 < μ₀^θ(E) < 1`
(`pcs.tex`, lines 491–498 & 716–778). -/
theorem exists_dichotomyPosterior_of_extremePoint {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ : ProbabilityMeasure Θ} {ε : ℝ} (hε : 0 < ε)
    (h_nondeg : ∃ E₀ : Set Θ, MeasurableSet E₀ ∧
      0 < (μ₀θ : Measure Θ) E₀ ∧ (μ₀θ : Measure Θ) E₀ < 1)
    {ν : ProbabilityMeasure Θ}
    (hν_ext : ν ∈ exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε)) :
    ∃ (E : Set Θ) (hE : MeasurableSet E),
      0 < (μ₀θ : Measure Θ) E ∧ (μ₀θ : Measure Θ) E < 1 ∧
      ν = dichotomyPosterior μ₀θ ε hE := by
  have hν : ν ∈ inferentialPrivacyPosteriorSet μ₀θ ε := hν_ext.1
  have hac : (ν : Measure Θ) ≪ (μ₀θ : Measure Θ) := hν.absolutelyContinuous
  let f : Θ → ℝ≥0∞ := (ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ)
  let g : Θ → ℝ := fun θ ↦ (f θ).toReal
  have hf_meas : Measurable f := Measure.measurable_rnDeriv _ _
  have hg_meas : Measurable g := hf_meas.ennreal_toReal
  have hf_lt_top : ∀ᵐ θ ∂(μ₀θ : Measure Θ), f θ < ⊤ := Measure.rnDeriv_lt_top _ _
  have h_lint_1 : ∫⁻ θ, f θ ∂(μ₀θ : Measure Θ) = 1 := by
    have hs := Measure.setLIntegral_rnDeriv hac Set.univ
    simp only [Measure.restrict_univ, measure_univ] at hs
    exact hs
  by_cases hν_eq_prior : ν = μ₀θ
  · exfalso
    obtain ⟨E₀, hE₀, hE₀_pos, hE₀_lt1⟩ := h_nondeg
    have h_rn1 : f =ᵐ[(μ₀θ : Measure Θ)] 1 := by
      have h_eq : (ν : Measure Θ) = (μ₀θ : Measure Θ) := congrArg Subtype.val hν_eq_prior
      have h_with : (μ₀θ : Measure Θ).withDensity f = (μ₀θ : Measure Θ).withDensity 1 := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac, h_eq, withDensity_one]
      exact (withDensity_eq_iff_of_sigmaFinite hf_meas.aemeasurable aemeasurable_const).mp h_with
    have hg1 : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ = 1 := by
      filter_upwards [h_rn1] with θ hθ
      simp [g, hθ]
    have h_half : 0 < ε / 2 := half_pos hε
    have h_exp_neg : Real.exp (-ε) * Real.exp (ε / 2) < 1 := by
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
      linarith
    have h_exp_pos : 1 < Real.exp (ε / 2) := Real.one_lt_exp_iff.mpr h_half
    refine not_extremePoint_of_strict_gap_on_event hε (Real.exp_pos (ε / 2))
      h_exp_neg h_exp_pos le_rfl hν ?_ hE₀ hE₀_pos hE₀_lt1 ?_ hν_ext
    · filter_upwards [hg1] with θ hθ
      change g θ ∈ _
      rw [hθ]
      exact ⟨h_exp_neg.le, h_exp_pos.le⟩
    · filter_upwards [hg1] with θ hθ _
      change g θ ∈ _
      rw [hθ]
      exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨h_ae_bounds, hm_ge, hm_le_M, hM_le, h_spread, h_strict⟩ :=
      inferentialPrivacy_rnDeriv_bounds hν
    obtain ⟨h_exp_neg_lt, hm_lt1, hM_gt1, hM_lt_exp⟩ := h_strict hν_eq_prior
    let m_inf : ℝ := essInf g (μ₀θ : Measure Θ)
    let M_sup : ℝ := essSup g (μ₀θ : Measure Θ)
    have hm_pos : 0 < m_inf := lt_trans (Real.exp_pos (-ε)) h_exp_neg_lt
    have hM_pos : 0 < M_sup := lt_trans zero_lt_one hM_gt1
    have h_exp_M_le_m : Real.exp (-ε) * M_sup ≤ m_inf := by
      have h1 : Real.exp (-ε) * M_sup ≤ Real.exp (-ε) * (Real.exp ε * m_inf) :=
        mul_le_mul_of_nonneg_left h_spread (Real.exp_nonneg _)
      have h2 : Real.exp (-ε) * (Real.exp ε * m_inf) = m_inf := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have hg_bdd_above : IsBoundedUnder (· ≤ ·) (ae (μ₀θ : Measure Θ)) g :=
      ⟨Real.exp ε, by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.2⟩
    have hg_bdd_below : IsBoundedUnder (· ≥ ·) (ae (μ₀θ : Measure Θ)) g :=
      ⟨Real.exp (-ε), by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.1⟩
    have h_global : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ∈ Set.Icc (Real.exp (-ε) * M_sup) M_sup := by
      filter_upwards [ae_essInf_le (f := g) hg_bdd_below, ae_le_essSup (f := g) hg_bdd_above]
        with θ hlo hhi
      exact ⟨h_exp_M_le_m.trans hlo, hhi⟩
    have hg_cobdd_below : IsCoboundedUnder (· ≥ ·) (ae (μ₀θ : Measure Θ)) g :=
      ⟨M_sup, fun a ha ↦ by
        have ha' : ∀ᵐ θ ∂(μ₀θ : Measure Θ), a ≤ g θ := ha
        have hae : ∀ᵐ θ ∂(μ₀θ : Measure Θ), a ≤ g θ ∧ g θ ≤ M_sup :=
          ha'.and (h_global.mono fun _ h ↦ h.2)
        obtain ⟨_, h1, h2⟩ := hae.exists
        exact h1.trans h2⟩
    have hg_cobdd_above : IsCoboundedUnder (· ≤ ·) (ae (μ₀θ : Measure Θ)) g :=
      ⟨Real.exp (-ε) * M_sup, fun a ha ↦ by
        have ha' : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ≤ a := ha
        have hae : ∀ᵐ θ ∂(μ₀θ : Measure Θ), Real.exp (-ε) * M_sup ≤ g θ ∧ g θ ≤ a :=
          (h_global.mono fun _ h ↦ h.1).and ha'
        obtain ⟨_, h1, h2⟩ := hae.exists
        exact h1.trans h2⟩
    have h_not_ae_le1 : ¬ (g ≤ᵐ[(μ₀θ : Measure Θ)] 1) := by
      intro hle1
      apply hν_eq_prior
      apply ProbabilityMeasure.toMeasure_injective
      have hfle1 : f ≤ᵐ[(μ₀θ : Measure Θ)] 1 := by
        filter_upwards [hle1, hf_lt_top] with θ hθ hfin
        have h1 : g θ ≤ 1 := hθ
        simp only [Pi.one_apply]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin.ne]
        exact ENNReal.ofReal_le_ofReal h1
      have hf1 := ae_eq_one_of_le_one_of_lintegral_eq_one (μ₀θ : Measure Θ) hf_meas hfle1 h_lint_1
      rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_congr_ae hf1, withDensity_one]
    have h_not_ae_ge1 : ¬ (1 ≤ᵐ[(μ₀θ : Measure Θ)] g) := by
      intro hge1
      apply hν_eq_prior
      apply ProbabilityMeasure.toMeasure_injective
      have hfge1 : 1 ≤ᵐ[(μ₀θ : Measure Θ)] f := by
        filter_upwards [hge1, hf_lt_top] with θ hθ hfin
        have h1 : (1 : ℝ) ≤ g θ := hθ
        simp only [Pi.one_apply]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin.ne]
        exact ENNReal.ofReal_le_ofReal h1
      have hf1 := ae_eq_one_of_one_le_of_lintegral_eq_one (μ₀θ : Measure Θ) hf_meas hfge1 h_lint_1
      rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_congr_ae hf1, withDensity_one]
    let B_top : Set Θ := {θ | g θ = M_sup}
    let B_bot : Set Θ := {θ | g θ = Real.exp (-ε) * M_sup}
    have hB_top_meas : MeasurableSet B_top := measurableSet_eq_fun hg_meas measurable_const
    have hB_bot_meas : MeasurableSet B_bot := measurableSet_eq_fun hg_meas measurable_const
    by_cases h_top0 : (μ₀θ : Measure Θ) B_top = 0
    · exfalso
      have h_lt_M : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ < M_sup := by
        have h_ne_top : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ≠ M_sup :=
          (ae_iff (p := fun θ ↦ g θ ≠ M_sup)).mpr (by simpa only [not_not] using h_top0)
        filter_upwards [ae_le_essSup (f := g) hg_bdd_above, h_ne_top] with θ hle hne
        exact lt_of_le_of_ne hle hne
      have h_ge1_pos : 0 < (μ₀θ : Measure Θ) {θ | 1 ≤ g θ ∧ g θ < M_sup} := by
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        apply h_not_ae_le1
        have h_ae_not : ∀ᵐ θ ∂(μ₀θ : Measure Θ), ¬ (1 ≤ g θ ∧ g θ < M_sup) :=
          (ae_iff (p := fun θ ↦ ¬ (1 ≤ g θ ∧ g θ < M_sup))).mpr
            (by simpa only [not_not] using h0)
        filter_upwards [h_lt_M, h_ae_not] with θ hlt hnot
        by_contra hgt1
        exact hnot ⟨le_of_not_ge hgt1, hlt⟩
      have h_union : {θ | 1 ≤ g θ ∧ g θ < M_sup} =
          ⋃ n : ℕ, {θ | 1 ≤ g θ ∧ g θ ≤ M_sup - 1 / ((n : ℝ) + 1)} := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (M_sup - g θ))
          refine ⟨n, h1, ?_⟩
          have hdiff : 0 < M_sup - g θ := sub_pos.mpr h2
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h_inv : 1 / ((n : ℝ) + 1) ≤ M_sup - g θ := by
            have hlt : 1 / (M_sup - g θ) < (n : ℝ) + 1 := lt_trans hn (by linarith)
            have hmul : 1 ≤ (M_sup - g θ) * ((n : ℝ) + 1) := by
              rw [mul_comm]
              exact ((div_lt_iff₀ hdiff).mp hlt).le
            exact (div_le_iff₀ hn_pos).mpr hmul
          linarith
        · rintro ⟨n, h1, h2⟩
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨h1, by linarith⟩
      rw [h_union] at h_ge1_pos
      obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null h_ge1_pos.ne'
      let Fn : Set Θ := {θ | 1 ≤ g θ ∧ g θ ≤ M_sup - 1 / ((n : ℝ) + 1)}
      have hFn_meas : MeasurableSet Fn :=
        (measurableSet_le measurable_const hg_meas).inter
          (measurableSet_le hg_meas measurable_const)
      have hFn_lt1 : (μ₀θ : Measure Θ) Fn < 1 := by
        have h_lt1_pos : 0 < (μ₀θ : Measure Θ) {θ | g θ < 1} :=
          pos_measure_lt_of_essInf_lt hg_cobdd_below hm_lt1
        have h_disj : Disjoint Fn {θ | g θ < 1} := Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge h1.1 h2
        have h_sum_le : (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) {θ | g θ < 1} ≤ 1 := by
          rw [← measure_union h_disj (measurableSet_lt hg_meas measurable_const)]
          exact prob_le_one
        calc (μ₀θ : Measure Θ) Fn
            < (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) {θ | g θ < 1} :=
              ENNReal.lt_add_right (measure_ne_top _ _) h_lt1_pos.ne'
          _ ≤ 1 := h_sum_le
      obtain ⟨θ₀, hθ₀⟩ := nonempty_of_measure_ne_zero hn_pos.ne'
      have hθ₀' : 1 ≤ g θ₀ ∧ g θ₀ ≤ M_sup - 1 / ((n : ℝ) + 1) := hθ₀
      have hc_le : (1 : ℝ) ≤ M_sup - 1 / ((n : ℝ) + 1) := hθ₀'.1.trans hθ₀'.2
      have h_exp_neg_lt1 : Real.exp (-ε) * M_sup < 1 := lt_of_le_of_lt h_exp_M_le_m hm_lt1
      have h_sub_lt_M : M_sup - 1 / ((n : ℝ) + 1) < M_sup :=
        sub_lt_self M_sup (by positivity)
      exact not_extremePoint_of_strict_gap_on_event hε hM_pos h_exp_neg_lt1 h_sub_lt_M hc_le
        hν h_global hFn_meas hn_pos hFn_lt1
        (ae_of_all _ fun _ h ↦ ⟨h.1, h.2⟩) hν_ext
    · by_cases h_bot0 : (μ₀θ : Measure Θ) B_bot = 0
      · exfalso
        have h_gt_bot : ∀ᵐ θ ∂(μ₀θ : Measure Θ), Real.exp (-ε) * M_sup < g θ := by
          have h_ne_bot : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ≠ Real.exp (-ε) * M_sup :=
            (ae_iff (p := fun θ ↦ g θ ≠ Real.exp (-ε) * M_sup)).mpr
              (by simpa only [not_not] using h_bot0)
          filter_upwards [h_global, h_ne_bot] with θ hgl hne
          exact lt_of_le_of_ne hgl.1 (Ne.symm hne)
        have h_le1_pos : 0 < (μ₀θ : Measure Θ) {θ | Real.exp (-ε) * M_sup < g θ ∧ g θ ≤ 1} := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          apply h_not_ae_ge1
          have h_ae_not : ∀ᵐ θ ∂(μ₀θ : Measure Θ), ¬ (Real.exp (-ε) * M_sup < g θ ∧ g θ ≤ 1) :=
            (ae_iff (p := fun θ ↦ ¬ (Real.exp (-ε) * M_sup < g θ ∧ g θ ≤ 1))).mpr
              (by simpa only [not_not] using h0)
          filter_upwards [h_gt_bot, h_ae_not] with θ hgt hnot
          by_contra hlt1
          exact hnot ⟨hgt, le_of_not_ge hlt1⟩
        have h_union : {θ | Real.exp (-ε) * M_sup < g θ ∧ g θ ≤ 1} =
            ⋃ n : ℕ, {θ | Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ ∧ g θ ≤ 1} := by
          ext θ
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / (g θ - Real.exp (-ε) * M_sup))
            refine ⟨n, ?_, h2⟩
            have hdiff : 0 < g θ - Real.exp (-ε) * M_sup := sub_pos.mpr h1
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h_inv : 1 / ((n : ℝ) + 1) ≤ g θ - Real.exp (-ε) * M_sup := by
              have hlt : 1 / (g θ - Real.exp (-ε) * M_sup) < (n : ℝ) + 1 :=
                lt_trans hn (by linarith)
              have hmul : 1 ≤ (g θ - Real.exp (-ε) * M_sup) * ((n : ℝ) + 1) := by
                rw [mul_comm]
                exact ((div_lt_iff₀ hdiff).mp hlt).le
              exact (div_le_iff₀ hn_pos).mpr hmul
            linarith
          · rintro ⟨n, h1, h2⟩
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact ⟨by linarith, h2⟩
        rw [h_union] at h_le1_pos
        obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null h_le1_pos.ne'
        let Fn : Set Θ := {θ | Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ ∧ g θ ≤ 1}
        have hFn_meas : MeasurableSet Fn :=
          (measurableSet_le measurable_const hg_meas).inter
            (measurableSet_le hg_meas measurable_const)
        have hFn_lt1 : (μ₀θ : Measure Θ) Fn < 1 := by
          have h_gt1_pos : 0 < (μ₀θ : Measure Θ) {θ | 1 < g θ} :=
            pos_measure_gt_of_lt_essSup hg_cobdd_above hM_gt1
          have h_disj : Disjoint Fn {θ | 1 < g θ} := Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge h1.2 h2
          have h_sum_le : (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) {θ | 1 < g θ} ≤ 1 := by
            rw [← measure_union h_disj (measurableSet_lt measurable_const hg_meas)]
            exact prob_le_one
          calc (μ₀θ : Measure Θ) Fn
              < (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) {θ | 1 < g θ} :=
                ENNReal.lt_add_right (measure_ne_top _ _) h_gt1_pos.ne'
            _ ≤ 1 := h_sum_le
        obtain ⟨θ₀, hθ₀⟩ := nonempty_of_measure_ne_zero hn_pos.ne'
        have hθ₀' : Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ₀ ∧ g θ₀ ≤ 1 := hθ₀
        have hc_le : Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ 1 := hθ₀'.1.trans hθ₀'.2
        have h_bot_lt : Real.exp (-ε) * M_sup <
            Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
        exact not_extremePoint_of_strict_gap_on_event hε hM_pos h_bot_lt hM_gt1 hc_le
          hν h_global hFn_meas hn_pos hFn_lt1
          (ae_of_all _ fun _ h ↦ ⟨h.1, h.2⟩) hν_ext
      · have h_top_pos : 0 < (μ₀θ : Measure Θ) B_top := pos_iff_ne_zero.mpr h_top0
        have h_bot_pos : 0 < (μ₀θ : Measure Θ) B_bot := pos_iff_ne_zero.mpr h_bot0
        have h_bot_lt_top : Real.exp (-ε) * M_sup < M_sup := by
          have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
          nlinarith
        have h_disj_tb : Disjoint B_top B_bot := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          dsimp only [B_top, B_bot, Set.mem_ofPred_eq] at h1 h2
          linarith
        have h_top_lt1 : (μ₀θ : Measure Θ) B_top < 1 := by
          have h_sum_le : (μ₀θ : Measure Θ) B_top + (μ₀θ : Measure Θ) B_bot ≤ 1 := by
            rw [← measure_union h_disj_tb hB_bot_meas]
            exact prob_le_one
          calc (μ₀θ : Measure Θ) B_top
              < (μ₀θ : Measure Θ) B_top + (μ₀θ : Measure Θ) B_bot :=
                ENNReal.lt_add_right (measure_ne_top _ _) h_bot_pos.ne'
            _ ≤ 1 := h_sum_le
        let U : Set Θ := {θ | Real.exp (-ε) * M_sup < g θ ∧ g θ < M_sup}
        by_cases hU_pos : 0 < (μ₀θ : Measure Θ) U
        · exfalso
          have h_union : U = ⋃ n : ℕ, {θ |
              Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ ∧
              g θ ≤ M_sup - 1 / ((n : ℝ) + 1)} := by
            ext θ
            simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨h1, h2⟩
              obtain ⟨n, hn⟩ := exists_nat_gt
                (max (1 / (g θ - Real.exp (-ε) * M_sup)) (1 / (M_sup - g θ)))
              refine ⟨n, ?_, ?_⟩
              · have hdiff : 0 < g θ - Real.exp (-ε) * M_sup := sub_pos.mpr h1
                have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have h_inv : 1 / ((n : ℝ) + 1) ≤ g θ - Real.exp (-ε) * M_sup := by
                  have hlt : 1 / (g θ - Real.exp (-ε) * M_sup) < (n : ℝ) + 1 :=
                    lt_trans (lt_of_le_of_lt (le_max_left _ _) hn) (by linarith)
                  have hmul : 1 ≤ (g θ - Real.exp (-ε) * M_sup) * ((n : ℝ) + 1) := by
                    rw [mul_comm]
                    exact ((div_lt_iff₀ hdiff).mp hlt).le
                  exact (div_le_iff₀ hn_pos).mpr hmul
                linarith
              · have hdiff : 0 < M_sup - g θ := sub_pos.mpr h2
                have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have h_inv : 1 / ((n : ℝ) + 1) ≤ M_sup - g θ := by
                  have hlt : 1 / (M_sup - g θ) < (n : ℝ) + 1 :=
                    lt_trans (lt_of_le_of_lt (le_max_right _ _) hn) (by linarith)
                  have hmul : 1 ≤ (M_sup - g θ) * ((n : ℝ) + 1) := by
                    rw [mul_comm]
                    exact ((div_lt_iff₀ hdiff).mp hlt).le
                  exact (div_le_iff₀ hn_pos).mpr hmul
                linarith
            · rintro ⟨n, h1, h2⟩
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              exact ⟨by linarith, by linarith⟩
          rw [h_union] at hU_pos
          obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null hU_pos.ne'
          let Fn : Set Θ := {θ | Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ ∧
              g θ ≤ M_sup - 1 / ((n : ℝ) + 1)}
          have hFn_meas : MeasurableSet Fn :=
            (measurableSet_le measurable_const hg_meas).inter
              (measurableSet_le hg_meas measurable_const)
          have hFn_lt1 : (μ₀θ : Measure Θ) Fn < 1 := by
            have h_disj : Disjoint Fn B_top := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
              dsimp only [B_top, Set.mem_ofPred_eq] at h2
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith [h1.2]
            have h_sum_le : (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) B_top ≤ 1 := by
              rw [← measure_union h_disj hB_top_meas]
              exact prob_le_one
            calc (μ₀θ : Measure Θ) Fn
                < (μ₀θ : Measure Θ) Fn + (μ₀θ : Measure Θ) B_top :=
                  ENNReal.lt_add_right (measure_ne_top _ _) h_top_pos.ne'
              _ ≤ 1 := h_sum_le
          obtain ⟨θ₀, hθ₀⟩ := nonempty_of_measure_ne_zero hn_pos.ne'
          have hθ₀' : Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ g θ₀ ∧
              g θ₀ ≤ M_sup - 1 / ((n : ℝ) + 1) := hθ₀
          have hc_le : Real.exp (-ε) * M_sup + 1 / ((n : ℝ) + 1) ≤ M_sup - 1 / ((n : ℝ) + 1) :=
            hθ₀'.1.trans hθ₀'.2
          exact not_extremePoint_of_strict_gap_on_event hε hM_pos
            (lt_add_of_pos_right _ (by positivity)) (sub_lt_self M_sup (by positivity)) hc_le
            hν h_global hFn_meas hn_pos hFn_lt1
            (ae_of_all _ fun _ h ↦ ⟨h.1, h.2⟩) hν_ext
        · rw [not_lt, nonpos_iff_eq_zero] at hU_pos
          refine ⟨B_top, hB_top_meas, h_top_pos, h_top_lt1, ?_⟩
          have hae_two : ∀ᵐ θ ∂(μ₀θ : Measure Θ),
              g θ = if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup := by
            have h_notU : ∀ᵐ θ ∂(μ₀θ : Measure Θ), θ ∉ U :=
              (ae_iff (p := fun θ ↦ θ ∉ U)).mpr
                (by simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hU_pos)
            filter_upwards [h_global, h_notU] with θ hgl hnotU
            by_cases hθB : θ ∈ B_top
            · simp only [hθB, ↓reduceIte]
              exact hθB
            · simp only [hθB, ↓reduceIte]
              dsimp only [B_top, Set.mem_ofPred_eq] at hθB
              have hlt : g θ < M_sup := lt_of_le_of_ne hgl.2 hθB
              by_contra hne_bot
              have hgt : Real.exp (-ε) * M_sup < g θ := lt_of_le_of_ne hgl.1 (Ne.symm hne_bot)
              exact hnotU ⟨hgt, hlt⟩
          let pE : ℝ := (μ₀θ : Measure Θ).real B_top
          let Z : ℝ := Real.exp ε * pE + (1 - pE)
          have hpE_pos : 0 < pE := ENNReal.toReal_pos h_top_pos.ne' (measure_ne_top _ _)
          have hpE_lt1 : pE < 1 := by
            have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top h_top_lt1
            change ((μ₀θ : Measure Θ) B_top).toReal < 1
            simpa using h
          have hZ_pos : 0 < Z := by
            dsimp only [Z]
            have h1 : 0 < Real.exp ε * pE := mul_pos (Real.exp_pos ε) hpE_pos
            linarith
          have hB_eq : (μ₀θ : Measure Θ) B_top = ENNReal.ofReal pE :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          have hBc_eq : (μ₀θ : Measure Θ) B_topᶜ = ENNReal.ofReal (1 - pE) := by
            rw [prob_compl_eq_one_sub (μ := (μ₀θ : Measure Θ)) hB_top_meas, hB_eq,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpE_pos.le]
          have h_f_two : f =ᵐ[(μ₀θ : Measure Θ)] fun θ ↦
              ENNReal.ofReal (if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup) := by
            filter_upwards [hae_two, hf_lt_top] with θ hθ hfin
            rw [← ENNReal.ofReal_toReal hfin.ne]
            exact congrArg ENNReal.ofReal hθ
          have h_lint_2 := h_lint_1
          rw [lintegral_congr_ae h_f_two, ← lintegral_add_compl _ hB_top_meas] at h_lint_2
          have h_on_top : ∫⁻ θ in B_top,
              ENNReal.ofReal (if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup)
              ∂(μ₀θ : Measure Θ) = ENNReal.ofReal M_sup * ENNReal.ofReal pE := by
            have hc : ∀ θ ∈ B_top,
                ENNReal.ofReal (if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup) =
                  ENNReal.ofReal M_sup := fun _ h ↦ by simp [h]
            rw [setLIntegral_congr_fun hB_top_meas hc, setLIntegral_const, hB_eq]
          have h_on_bot : ∫⁻ θ in B_topᶜ,
              ENNReal.ofReal (if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup)
              ∂(μ₀θ : Measure Θ) =
                ENNReal.ofReal (Real.exp (-ε) * M_sup) * ENNReal.ofReal (1 - pE) := by
            have hc : ∀ θ ∈ B_topᶜ,
                ENNReal.ofReal (if θ ∈ B_top then M_sup else Real.exp (-ε) * M_sup) =
                  ENNReal.ofReal (Real.exp (-ε) * M_sup) := fun _ h ↦ by
              simp only [Set.mem_compl_iff] at h
              simp [h]
            rw [setLIntegral_congr_fun hB_top_meas.compl hc, setLIntegral_const, hBc_eq]
          rw [h_on_top, h_on_bot, ← ENNReal.ofReal_mul hM_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hM_pos.le),
            ← ENNReal.ofReal_add (mul_nonneg hM_pos.le hpE_pos.le)
              (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hM_pos.le) (sub_nonneg.mpr hpE_lt1.le)),
            ← ENNReal.ofReal_one] at h_lint_2
          have h_sum_real := (ENNReal.ofReal_eq_ofReal_iff
            (add_nonneg (mul_nonneg hM_pos.le hpE_pos.le)
              (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hM_pos.le) (sub_nonneg.mpr hpE_lt1.le)))
            zero_le_one).mp h_lint_2
          have hM_val : M_sup = Real.exp ε / Z := by
            have h_fac : M_sup * (Real.exp (-ε) * Z) = 1 := by
              calc M_sup * (Real.exp (-ε) * Z)
                  = M_sup * (Real.exp (-ε) * (Real.exp ε * pE + (1 - pE))) := rfl
                _ = M_sup * ((Real.exp (-ε) * Real.exp ε) * pE + Real.exp (-ε) * (1 - pE)) := by
                    ring
                _ = M_sup * pE + (Real.exp (-ε) * M_sup) * (1 - pE) := by
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
                    ring
                _ = 1 := h_sum_real
            have h_mul_exp : M_sup * Z = Real.exp ε := by
              calc M_sup * Z
                  = (M_sup * (Real.exp (-ε) * Z)) * Real.exp ε := by
                    calc M_sup * Z
                        = M_sup * ((Real.exp (-ε) * Real.exp ε) * Z) := by
                          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
                      _ = (M_sup * (Real.exp (-ε) * Z)) * Real.exp ε := by ring
                _ = 1 * Real.exp ε := by rw [h_fac]
                _ = Real.exp ε := one_mul _
            exact (eq_div_iff hZ_pos.ne').mpr h_mul_exp
          have hM_bot_val : Real.exp (-ε) * M_sup = 1 / Z := by
            rw [hM_val]
            calc Real.exp (-ε) * (Real.exp ε / Z)
                = (Real.exp (-ε) * Real.exp ε) / Z := by ring
              _ = 1 / Z := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          apply ProbabilityMeasure.toMeasure_injective
          have h_dich_coe : (dichotomyPosterior μ₀θ ε hB_top_meas : Measure Θ) =
              (μ₀θ : Measure Θ).withDensity (dichotomyDensity μ₀θ ε B_top) := rfl
          rw [← Measure.withDensity_rnDeriv_eq _ _ hac, h_dich_coe]
          refine withDensity_congr_ae ?_
          filter_upwards [h_f_two] with θ hθ
          change f θ = dichotomyDensity μ₀θ ε B_top θ
          rw [hθ, dichotomyDensity_def]
          dsimp only [pE, Z]
          split_ifs with hθB
          · exact congrArg ENNReal.ofReal hM_val
          · exact congrArg ENNReal.ofReal hM_bot_val

/-- On a Polish Borel space `Θ`, the `ε`-inferential privacy posterior set `ℐ` is closed in the
weak topology on `ProbabilityMeasure Θ`. -/
theorem isClosed_inferentialPrivacyPosteriorSet {Θ : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) :
    IsClosed (inferentialPrivacyPosteriorSet μ₀θ ε) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u ν hu hlim
  have h_open_closed : ∀ U₁ F₂ : Set Θ, IsOpen U₁ → IsClosed F₂ →
      (ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂ ≤
        ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * (ν : Measure Θ) F₂) := by
    intro U₁ F₂ hU₁ hF₂
    rcases eq_or_ne ((ν : Measure Θ) U₁) 0 with hU₁_zero | hU₁_ne
    · simp [hU₁_zero]
    rcases eq_or_ne ((μ₀θ : Measure Θ) F₂) 0 with hF₂_zero | hF₂_ne
    · simp [hF₂_zero]
    have h_step : ∀ r₁ r₂ : ℝ≥0∞, r₁ < (ν : Measure Θ) U₁ → (ν : Measure Θ) F₂ < r₂ →
        r₁ * (μ₀θ : Measure Θ) F₂ ≤
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * r₂) := by
      intro r₁ r₂ hr₁ hr₂
      have h_ev1 : ∀ᶠ n in atTop, r₁ < (u n : Measure Θ) U₁ :=
        eventually_lt_of_lt_liminf
          (hr₁.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU₁))
      have h_ev2 : ∀ᶠ n in atTop, (u n : Measure Θ) F₂ < r₂ :=
        eventually_lt_of_limsup_lt
          ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF₂).trans_lt hr₂)
      obtain ⟨n, hn1, hn2⟩ := (h_ev1.and h_ev2).exists
      calc r₁ * (μ₀θ : Measure Θ) F₂
          ≤ (u n : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂ := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) *
              ((μ₀θ : Measure Θ) U₁ * (u n : Measure Θ) F₂) :=
            hu n U₁ F₂ hU₁.measurableSet hF₂.measurableSet
        _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * r₂) := by gcongr
    have h_for_r₂ : ∀ r₂ : ℝ≥0∞, (ν : Measure Θ) F₂ < r₂ →
        (ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂ ≤
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * r₂) := by
      intro r₂ hr₂
      rw [← ENNReal.le_div_iff_mul_le (Or.inl hF₂_ne) (Or.inl (measure_ne_top _ _))]
      refine le_of_forall_lt_imp_le_of_dense fun r₁ hr₁ ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hF₂_ne) (Or.inl (measure_ne_top _ _))]
      exact h_step r₁ r₂ hr₁ hr₂
    let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) U₁
    rcases eq_or_ne C 0 with hC0 | hC_ne
    · have h_lt : (ν : Measure Θ) F₂ < (ν : Measure Θ) F₂ + 1 :=
        ENNReal.lt_add_right (measure_ne_top _ _) one_ne_zero
      have h0 := h_for_r₂ ((ν : Measure Θ) F₂ + 1) h_lt
      have hC0' :
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * ((ν : Measure Θ) F₂ + 1)) = 0 := by
        rw [← mul_assoc]; exact mul_eq_zero.mpr (Or.inl hC0)
      have hC0'' :
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * (ν : Measure Θ) F₂) = 0 := by
        rw [← mul_assoc]; exact mul_eq_zero.mpr (Or.inl hC0)
      rw [hC0', nonpos_iff_eq_zero] at h0
      rw [h0, hC0'']
    · have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h_div : ((ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂) / C ≤ (ν : Measure Θ) F₂ := by
        refine le_of_forall_gt_imp_ge_of_dense fun r₂ hr₂ ↦ ?_
        rw [ENNReal.div_le_iff_le_mul (Or.inl hC_ne) (Or.inl hC_top)]
        calc (ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂
            ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * r₂) := h_for_r₂ r₂ hr₂
          _ = r₂ * C := by dsimp only [C]; ring
      rw [ENNReal.div_le_iff_le_mul (Or.inl hC_ne) (Or.inl hC_top)] at h_div
      calc (ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂
          ≤ (ν : Measure Θ) F₂ * C := h_div
        _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * (ν : Measure Θ) F₂) := by
            dsimp only [C]; ring
  have h_meas_closed : ∀ B₁ F₂ : Set Θ, MeasurableSet B₁ → IsClosed F₂ →
      (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) F₂ ≤
        ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) F₂) := by
    intro B₁ F₂ _ hF₂
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε) * (ν : Measure Θ) F₂
    have h_for_r : ∀ r : ℝ≥0∞, (μ₀θ : Measure Θ) B₁ < r →
        (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) F₂ ≤ r * C₁ := by
      intro r hr
      obtain ⟨U₁, hB₁U₁, hU₁_open, hU₁_lt⟩ := Set.exists_isOpen_lt_of_lt B₁ r hr
      calc (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) F₂
          ≤ (ν : Measure Θ) U₁ * (μ₀θ : Measure Θ) F₂ := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) U₁ * (ν : Measure Θ) F₂) :=
            h_open_closed U₁ F₂ hU₁_open hF₂
        _ ≤ ENNReal.ofReal (Real.exp ε) * (r * (ν : Measure Θ) F₂) := by gcongr
        _ = r * C₁ := by dsimp only [C₁]; ring
    rcases eq_or_ne C₁ 0 with hC₁0 | hC₁_ne
    · have h_lt : (μ₀θ : Measure Θ) B₁ < (μ₀θ : Measure Θ) B₁ + 1 :=
        ENNReal.lt_add_right (measure_ne_top _ _) one_ne_zero
      have h0 := h_for_r ((μ₀θ : Measure Θ) B₁ + 1) h_lt
      rw [hC₁0, mul_zero, nonpos_iff_eq_zero] at h0
      have h_rhs0 :
          ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) F₂) = 0 := by
        calc ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) F₂)
            = (μ₀θ : Measure Θ) B₁ * C₁ := by dsimp only [C₁]; ring
          _ = 0 := by rw [hC₁0, mul_zero]
      rw [h0, h_rhs0]
    · have hC₁_top : C₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h_div : ((ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) F₂) / C₁ ≤ (μ₀θ : Measure Θ) B₁ := by
        refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
        rw [ENNReal.div_le_iff_le_mul (Or.inl hC₁_ne) (Or.inl hC₁_top)]
        exact h_for_r r hr
      rw [ENNReal.div_le_iff_le_mul (Or.inl hC₁_ne) (Or.inl hC₁_top)] at h_div
      calc (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) F₂
          ≤ (μ₀θ : Measure Θ) B₁ * C₁ := h_div
        _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) F₂) := by
            dsimp only [C₁]; ring
  intro B₁ B₂ hB₁ hB₂
  rcases eq_or_ne ((ν : Measure Θ) B₁) 0 with hB₁0 | hB₁_ne
  · simp [hB₁0]
  have h_for_r : ∀ r : ℝ≥0∞, r < (μ₀θ : Measure Θ) B₂ →
      (ν : Measure Θ) B₁ * r ≤
        ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) B₂) := by
    intro r hr
    obtain ⟨K₂, hK₂B₂, hK₂_comp, hK₂_gt⟩ := hB₂.exists_lt_isCompact hr
    calc (ν : Measure Θ) B₁ * r
        ≤ (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) K₂ := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) K₂) :=
          h_meas_closed B₁ K₂ hB₁ hK₂_comp.isClosed
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) B₂) := by
          gcongr
  rw [mul_comm ((ν : Measure Θ) B₁),
    ← ENNReal.le_div_iff_mul_le (Or.inl hB₁_ne) (Or.inl (measure_ne_top _ _))]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hB₁_ne) (Or.inl (measure_ne_top _ _)), mul_comm]
  exact h_for_r r hr

/-- On a Polish Borel space `Θ`, the `ε`-inferential privacy posterior set `ℐ` is compact in the
weak topology on `ProbabilityMeasure Θ`. -/
theorem isCompact_inferentialPrivacyPosteriorSet {Θ : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) :
    IsCompact (inferentialPrivacyPosteriorSet μ₀θ ε) := by
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure Θ) : Measure Θ) | ν ∈ inferentialPrivacyPosteriorSet μ₀θ ε} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos ε)
    have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    let δ : ℝ≥0∞ := min 1 (η / c)
    have hδ_pos : 0 < δ :=
      lt_min zero_lt_one (ENNReal.div_pos hη.ne' hc_top)
    obtain ⟨K, hK_comp, hK_single⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μ₀θ : Measure Θ)))) δ hδ_pos
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    have hμ₀K : (μ₀θ : Measure Θ) Kᶜ ≤ δ := hK_single _ (Set.mem_singleton _)
    calc (ν : Measure Θ) Kᶜ
        ≤ c * (μ₀θ : Measure Θ) Kᶜ := hν.le_exp_mul hK_comp.isClosed.measurableSet.compl
      _ ≤ c * δ := by gcongr
      _ ≤ c * (η / c) := by gcongr; exact min_le_right _ _
      _ ≤ η := ENNReal.mul_div_le
  have hcomp_cl := isCompact_closure_of_isTightMeasureSet htight
  rwa [(isClosed_inferentialPrivacyPosteriorSet μ₀θ ε).closure_eq] at hcomp_cl

/-- The set of two-level dichotomy posteriors `ν_E` (`0 < μ₀^θ(E) < 1`) for prior `μ₀^θ` and
privacy budget `ε` (`pcs.tex`, eq. `\eqref{prp_Dichotomy}`, lines 493–497). -/
def dichotomyPosteriorSet {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) : Set (ProbabilityMeasure Θ) :=
  {ν | ∃ (E : Set Θ) (hE : MeasurableSet E),
    0 < (μ₀θ : Measure Θ) E ∧ (μ₀θ : Measure Θ) E < 1 ∧
    ν = dichotomyPosterior μ₀θ ε hE}

/-- **Proposition 2 (`\label{prp:ip-froniter}`, Full Frontier Characterization)**: on a Polish Borel
space `Θ`, for `ε > 0` and any non-degenerate prior `μ₀^θ` (possessing a measurable event `E₀` with
`0 < μ₀^θ(E₀) < 1`), a posterior distribution `γ ∈ Δ(Δ(Θ))` belongs to the Blackwell frontier
`\overline{𝒫}_ℐ` of `ε`-inferential privacy if and only if `γ` concentrates on the two-level
dichotomy posteriors `dichotomyPosteriorSet μ₀θ ε` (`pcs.tex`, lines 491–498). -/
theorem mem_frontier_exPostPermissibleSet_inferentialPrivacy_iff {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {μ₀θ : ProbabilityMeasure Θ} {ε : ℝ} (hε : 0 < ε)
    (h_nondeg : ∃ E₀ : Set Θ, MeasurableSet E₀ ∧
      0 < (μ₀θ : Measure Θ) E₀ ∧ (μ₀θ : Measure Θ) E₀ < 1)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    γ ∈ frontier (exPostPermissibleSet (inferentialPrivacyPosteriorSet μ₀θ ε)) ↔
      (γ : Measure (ProbabilityMeasure Θ)) (dichotomyPosteriorSet μ₀θ ε)ᶜ = 0 := by
  have hext_eq :
      exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε) =
        dichotomyPosteriorSet μ₀θ ε := by
    ext ν
    exact ⟨fun h ↦ exists_dichotomyPosterior_of_extremePoint hε h_nondeg h,
      fun ⟨_, hE, hpos, hlt, h_eq⟩ ↦
        h_eq ▸ dichotomyPosterior_mem_extremePoints μ₀θ hε.le hE hpos hlt⟩
  rw [mem_frontier_exPostPermissibleSet_iff
    (isCompact_inferentialPrivacyPosteriorSet μ₀θ ε)
    (isMeasureConvex_inferentialPrivacyPosteriorSet μ₀θ ε), hext_eq]

end InferentialPrivacyNecessity

end Papers.arxiv_2511_21196
