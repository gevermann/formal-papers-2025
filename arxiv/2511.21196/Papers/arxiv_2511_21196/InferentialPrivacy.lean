/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.ExPostPrivacy
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Inferential Privacy and Extreme-Point Characterization

This module formalizes the inferential privacy application of Section 4.1 (`pcs.tex`, lines 476–502)
and Appendix Section A.2 (`pcs.tex`, lines 647–715) of Zhang Xu and Wei Zhao,
*Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

1. **Inferential Privacy (`\label{def:ip}`, repaired eq. `(1)`)**:
   - `IsInferentialPrivacyPosterior` and `inferentialPrivacyPosteriorSet`: `ε`-inferential
     privacy constraint with prior `μ₀^θ` on the right-hand side
     (`ν(B') / ν(B'') ≤ e^ε · μ₀^θ(B') / μ₀^θ(B'')`, cleared of denominators).
   - `isMeasureConvex_inferentialPrivacyPosteriorSet`: measure convexity of `ℐ`.
2. **Appendix Radon–Nikodym & Essential-Supremum Lemma (`pcs.tex`, lines 647–705)**:
   - `inferentialPrivacy_rnDeriv_bounds`: for every `ν ∈ ℐ`, `ν ≪ μ₀^θ`, the Radon–Nikodym
     derivative `g = dν / dμ₀^θ` takes values in `[e^{-ε}, e^ε]` `μ₀^θ`-a.e., its essential
     supremum `M_sup` and essential infimum `m_inf` satisfy `M_sup ≤ e^ε · m_inf`, and
     `ν ≠ μ₀^θ → e^{-ε} < m_inf < 1 < M_sup < e^ε`.
3. **Proposition 2 (`\label{prp:ip-froniter}`, Sufficiency)**:
   - `dichotomyPosterior_mem_extremePoints`: every two-level dichotomy posterior `ν_E`
     (`0 < μ₀^θ(E) < 1`, `ε ≥ 0`) is an extreme point of `ℐ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BigOperators

namespace Papers.arxiv_2511_21196

/-! ### Inferential Privacy (`\label{def:ip}`) & Proposition 2 (`\label{prp:ip-froniter}`) -/

section InferentialPrivacy

/-- Cleared-denominator `ε`-inferential privacy predicate (`\label{def:ip}`, `pcs.tex` eq. `(1)`
with the prior `μ₀^θ` on the right-hand side): for all measurable `B₁, B₂ ⊆ Θ`,
`ν(B₁) * μ₀^θ(B₂) ≤ e^ε * (μ₀^θ(B₁) * ν(B₂))`. -/
def IsInferentialPrivacyPosterior {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) (ν : ProbabilityMeasure Θ) : Prop :=
  ∀ B₁ B₂ : Set Θ, MeasurableSet B₁ → MeasurableSet B₂ →
    (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂ ≤
      ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) B₂)

/-- The set `ℐ` of `ε`-inferentially-private posterior beliefs (`pcs.tex`, line 489). -/
def inferentialPrivacyPosteriorSet {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) : Set (ProbabilityMeasure Θ) :=
  {ν | IsInferentialPrivacyPosterior μ₀θ ε ν}

lemma isMeasureConvex_inferentialPrivacyPosteriorSet {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) :
    IsMeasureConvex (inferentialPrivacyPosteriorSet μ₀θ ε) := by
  intro ν₁ hν₁ ν₂ hν₂ α hα0 hα1 ν hν B₁ B₂ hB₁ hB₂
  rw [hν, add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
    add_mul, mul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : ENNReal.ofReal α * (ν₁ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂ ≤
      ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
        (ENNReal.ofReal α * (ν₁ : Measure Θ) B₂)) := by
    calc ENNReal.ofReal α * (ν₁ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂
        = ENNReal.ofReal α * ((ν₁ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂) := by ring
      _ ≤ ENNReal.ofReal α *
            (ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν₁ : Measure Θ) B₂)) :=
          mul_le_mul_of_nonneg_left (hν₁ B₁ B₂ hB₁ hB₂) zero_le
      _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
            (ENNReal.ofReal α * (ν₁ : Measure Θ) B₂)) := by ring
  have h2 : ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂ ≤
      ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
        (ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₂)) := by
    calc ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂
        = ENNReal.ofReal (1 - α) * ((ν₂ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂) := by ring
      _ ≤ ENNReal.ofReal (1 - α) *
            (ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν₂ : Measure Θ) B₂)) :=
          mul_le_mul_of_nonneg_left (hν₂ B₁ B₂ hB₁ hB₂) zero_le
      _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
            (ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₂)) := by ring
  calc ENNReal.ofReal α * (ν₁ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂ +
        ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂
      ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
          (ENNReal.ofReal α * (ν₁ : Measure Θ) B₂)) +
        ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
          (ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₂)) := add_le_add h1 h2
    _ = ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ *
          (ENNReal.ofReal α * (ν₁ : Measure Θ) B₂) +
          (μ₀θ : Measure Θ) B₁ * (ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) B₂)) := by ring

lemma IsInferentialPrivacyPosterior.le_exp_mul {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ ν : ProbabilityMeasure Θ} {ε : ℝ}
    (hν : IsInferentialPrivacyPosterior μ₀θ ε ν) {B : Set Θ} (hB : MeasurableSet B) :
    (ν : Measure Θ) B ≤ ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) B := by
  have h := hν B Set.univ hB MeasurableSet.univ
  simpa using h

lemma IsInferentialPrivacyPosterior.exp_neg_mul_le {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ ν : ProbabilityMeasure Θ} {ε : ℝ}
    (hν : IsInferentialPrivacyPosterior μ₀θ ε ν) {B : Set Θ} (hB : MeasurableSet B) :
    ENNReal.ofReal (Real.exp (-ε)) * (μ₀θ : Measure Θ) B ≤ (ν : Measure Θ) B := by
  have h := hν Set.univ B MeasurableSet.univ hB
  simp only [measure_univ, one_mul] at h
  calc ENNReal.ofReal (Real.exp (-ε)) * (μ₀θ : Measure Θ) B
      ≤ ENNReal.ofReal (Real.exp (-ε)) *
          (ENNReal.ofReal (Real.exp ε) * (ν : Measure Θ) B) := by gcongr
    _ = (ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε)) * (ν : Measure Θ) B := by
        ring
    _ = (ν : Measure Θ) B := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]

lemma IsInferentialPrivacyPosterior.absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ ν : ProbabilityMeasure Θ} {ε : ℝ}
    (hν : IsInferentialPrivacyPosterior μ₀θ ε ν) :
    (ν : Measure Θ) ≪ (μ₀θ : Measure Θ) := by
  intro B hB0
  have h1 : (ν : Measure Θ) (toMeasurable (μ₀θ : Measure Θ) B) ≤
      ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) (toMeasurable (μ₀θ : Measure Θ) B) :=
    hν.le_exp_mul (measurableSet_toMeasurable _ _)
  rw [measure_toMeasurable, hB0, mul_zero] at h1
  exact measure_mono_null (subset_toMeasurable _ _) (nonpos_iff_eq_zero.mp h1)

private lemma eq_zero_of_one_div_nat_mul_eq_zero {n : ℕ} {x : ℝ≥0∞}
    (hx : ((1 : ℝ≥0∞) / (n + 1)) * x = 0) : x = 0 := by
  rcases mul_eq_zero.mp hx with h0 | h0
  · exfalso
    have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) :=
      ENNReal.div_pos one_ne_zero
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact hpos.ne' h0
  · exact h0

theorem ae_eq_one_of_le_one_of_lintegral_eq_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → ℝ≥0∞} (hf : Measurable f)
    (hle : f ≤ᵐ[μ] 1) (hint : ∫⁻ θ, f θ ∂μ = 1) :
    f =ᵐ[μ] 1 := by
  have hlt0 : μ {θ | f θ < 1} = 0 := by
    have h_sub : {θ | f θ < 1} ⊆
        ⋃ n : ℕ, {θ | f θ + (1 : ℝ≥0∞) / (n + 1) ≤ 1} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hθ ⊢
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hθ).ne'
      refine ⟨n, ?_⟩
      have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 - f θ :=
        le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)) hn.le
      have h1 := add_le_add_right hn' (f θ)
      rw [add_tsub_cancel_iff_le.mpr hθ.le] at h1
      simpa [one_div] using h1
    refine measure_mono_null h_sub (measure_iUnion_null fun n ↦ ?_)
    let Bn : Set Θ := {θ | f θ + (1 : ℝ≥0∞) / (n + 1) ≤ 1}
    have hBn_meas : MeasurableSet Bn := measurableSet_le (hf.add measurable_const) measurable_const
    have h_on_Bn : ∫⁻ θ in Bn, (f θ + (1 : ℝ≥0∞) / (n + 1)) ∂μ ≤ μ Bn := by
      have h_const : ∫⁻ _ in Bn, (1 : ℝ≥0∞) ∂μ = μ Bn := by simp
      rw [← h_const]
      exact setLIntegral_mono' hBn_meas fun _ h ↦ h
    have h_on_Bnc : ∫⁻ θ in Bnᶜ, f θ ∂μ ≤ μ Bnᶜ := by
      have h_const : ∫⁻ _ in Bnᶜ, (1 : ℝ≥0∞) ∂μ = μ Bnᶜ := by simp
      rw [← h_const]
      exact setLIntegral_mono_ae' hBn_meas.compl (by filter_upwards [hle] with _ h _; exact h)
    have h_split : ∫⁻ θ, f θ ∂μ = (∫⁻ θ in Bn, f θ ∂μ) + (∫⁻ θ in Bnᶜ, f θ ∂μ) :=
      (lintegral_add_compl f hBn_meas).symm
    have h_add_Bn : (∫⁻ θ in Bn, f θ ∂μ) + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn ≤ μ Bn := by
      have h_const : ∫⁻ _ in Bn, ((1 : ℝ≥0∞) / (n + 1)) ∂μ = ((1 : ℝ≥0∞) / (n + 1)) * μ Bn :=
        setLIntegral_const Bn _
      rw [← h_const, ← lintegral_add_left hf]
      exact h_on_Bn
    have h_total : 1 + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn ≤ 1 := by
      calc 1 + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn
          = (∫⁻ θ, f θ ∂μ) + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn := by rw [hint]
        _ = ((∫⁻ θ in Bn, f θ ∂μ) + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn) +
              (∫⁻ θ in Bnᶜ, f θ ∂μ) := by rw [h_split]; ring
        _ ≤ μ Bn + μ Bnᶜ := add_le_add h_add_Bn h_on_Bnc
        _ = 1 := (measure_add_measure_compl hBn_meas).trans measure_univ
    have h_term0 : ((1 : ℝ≥0∞) / (n + 1)) * μ Bn = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (h_total.trans (by simp)))
    exact eq_zero_of_one_div_nat_mul_eq_zero h_term0
  have hae_not : ∀ᵐ θ ∂μ, ¬ f θ < 1 := by
    rw [ae_iff]
    simpa only [not_not] using hlt0
  filter_upwards [hle, hae_not] with θ h1 h2
  exact le_antisymm h1 (not_lt.mp h2)

theorem ae_eq_one_of_one_le_of_lintegral_eq_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → ℝ≥0∞} (hf : Measurable f)
    (hge : 1 ≤ᵐ[μ] f) (hint : ∫⁻ θ, f θ ∂μ = 1) :
    f =ᵐ[μ] 1 := by
  have hgt0 : μ {θ | 1 < f θ} = 0 := by
    have h_sub : {θ | 1 < f θ} ⊆
        ⋃ n : ℕ, {θ | 1 + (1 : ℝ≥0∞) / (n + 1) ≤ f θ} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hθ ⊢
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hθ).ne'
      refine ⟨n, ?_⟩
      have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ f θ - 1 :=
        le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)) hn.le
      have h1 := add_le_add_right hn' 1
      rw [add_tsub_cancel_iff_le.mpr hθ.le] at h1
      simpa [one_div] using h1
    refine measure_mono_null h_sub (measure_iUnion_null fun n ↦ ?_)
    let Bn : Set Θ := {θ | 1 + (1 : ℝ≥0∞) / (n + 1) ≤ f θ}
    have hBn_meas : MeasurableSet Bn := measurableSet_le measurable_const hf
    have h_on_Bn : μ Bn + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn ≤ ∫⁻ θ in Bn, f θ ∂μ := by
      have h_const : ∫⁻ _ in Bn, (1 + (1 : ℝ≥0∞) / (n + 1)) ∂μ =
          μ Bn + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn := by
        rw [setLIntegral_const, add_mul, one_mul]
      rw [← h_const]
      exact setLIntegral_mono' hBn_meas fun _ h ↦ h
    have h_on_Bnc : μ Bnᶜ ≤ ∫⁻ θ in Bnᶜ, f θ ∂μ := by
      have h_const : ∫⁻ _ in Bnᶜ, (1 : ℝ≥0∞) ∂μ = μ Bnᶜ := by simp
      rw [← h_const]
      exact setLIntegral_mono_ae' hBn_meas.compl (by filter_upwards [hge] with _ h _; exact h)
    have h_split : ∫⁻ θ, f θ ∂μ = (∫⁻ θ in Bn, f θ ∂μ) + (∫⁻ θ in Bnᶜ, f θ ∂μ) :=
      (lintegral_add_compl f hBn_meas).symm
    have h_total : 1 + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn ≤ 1 := by
      calc 1 + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn
          = (μ Bn + μ Bnᶜ) + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn := by
            rw [(measure_add_measure_compl hBn_meas).trans measure_univ]
        _ = (μ Bn + ((1 : ℝ≥0∞) / (n + 1)) * μ Bn) + μ Bnᶜ := by ring
        _ ≤ (∫⁻ θ in Bn, f θ ∂μ) + (∫⁻ θ in Bnᶜ, f θ ∂μ) := add_le_add h_on_Bn h_on_Bnc
        _ = ∫⁻ θ, f θ ∂μ := h_split.symm
        _ = 1 := hint
    have h_term0 : ((1 : ℝ≥0∞) / (n + 1)) * μ Bn = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (h_total.trans (by simp)))
    exact eq_zero_of_one_div_nat_mul_eq_zero h_term0
  have hae_not : ∀ᵐ θ ∂μ, ¬ 1 < f θ := by
    rw [ae_iff]
    simpa only [not_not] using hgt0
  filter_upwards [hge, hae_not] with θ h1 h2
  exact le_antisymm (not_lt.mp h2) h1

theorem pos_measure_lt_of_essInf_lt {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {g : Θ → ℝ} (hb : IsCoboundedUnder (· ≥ ·) (ae μ) g) {c : ℝ} (hlt : essInf g μ < c) :
    0 < μ {θ | g θ < c} := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae : ∀ᵐ θ ∂μ, c ≤ g θ := by
    rw [ae_iff]
    simpa only [not_le] using h0
  exact not_le_of_gt hlt (le_essInf_of_ae_le c hae hb)

theorem pos_measure_gt_of_lt_essSup {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {g : Θ → ℝ} (hb : IsCoboundedUnder (· ≤ ·) (ae μ) g) {c : ℝ} (hlt : c < essSup g μ) :
    0 < μ {θ | c < g θ} := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae : ∀ᵐ θ ∂μ, g θ ≤ c := by
    rw [ae_iff]
    simpa only [not_le] using h0
  exact not_le_of_gt hlt (essSup_le_of_ae_le c hae hb)

/-- **Appendix Radon–Nikodym Lemma (`pcs.tex`, lines 647–705)**: for any `ε`-inferentially
private posterior `ν ∈ ℐ`, the Radon–Nikodym derivative `g = dν / dμ₀^θ` takes values in
`[e^{-ε}, e^ε]` `μ₀^θ`-a.e., its essential supremum `M_sup` and essential infimum `m_inf` satisfy
`M_sup ≤ e^ε · m_inf`, and whenever `ν ≠ μ₀^θ` we have `e^{-ε} < m_inf < 1 < M_sup < e^ε`. -/
theorem inferentialPrivacy_rnDeriv_bounds {Θ : Type*} [MeasurableSpace Θ]
    {μ₀θ ν : ProbabilityMeasure Θ} {ε : ℝ}
    (hν : IsInferentialPrivacyPosterior μ₀θ ε ν) :
    let g : Θ → ℝ := fun θ ↦ ((ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ) θ).toReal
    let m_inf : ℝ := essInf g (μ₀θ : Measure Θ)
    let M_sup : ℝ := essSup g (μ₀θ : Measure Θ)
    (∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ∈ Set.Icc (Real.exp (-ε)) (Real.exp ε)) ∧
    Real.exp (-ε) ≤ m_inf ∧ m_inf ≤ M_sup ∧ M_sup ≤ Real.exp ε ∧
    M_sup ≤ Real.exp ε * m_inf ∧
    (ν ≠ μ₀θ → Real.exp (-ε) < m_inf ∧ m_inf < 1 ∧ 1 < M_sup ∧ M_sup < Real.exp ε) := by
  intro g m_inf M_sup
  have hac : (ν : Measure Θ) ≪ (μ₀θ : Measure Θ) := hν.absolutelyContinuous
  let f : Θ → ℝ≥0∞ := (ν : Measure Θ).rnDeriv (μ₀θ : Measure Θ)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv _ _
  have hg_meas : Measurable g := hf_meas.ennreal_toReal
  have hf_lt_top : ∀ᵐ θ ∂(μ₀θ : Measure Θ), f θ < ⊤ := Measure.rnDeriv_lt_top _ _
  have h_ae_bounds : ∀ᵐ θ ∂(μ₀θ : Measure Θ),
      g θ ∈ Set.Icc (Real.exp (-ε)) (Real.exp ε) := by
    have h_upper : (μ₀θ : Measure Θ) {θ | Real.exp ε < g θ} = 0 := by
      have h_sub : {θ | Real.exp ε < g θ} ⊆
          ⋃ n : ℕ, {θ | ENNReal.ofReal (Real.exp ε) + (1 : ℝ≥0∞) / (n + 1) ≤ f θ} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hθ ⊢
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (g θ - Real.exp ε))
        refine ⟨n, ?_⟩
        have hdiff : 0 < g θ - Real.exp ε := sub_pos.mpr hθ
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        have h_inv : 1 / ((n : ℝ) + 1) ≤ g θ - Real.exp ε := by
          have hlt : 1 / (g θ - Real.exp ε) < (n : ℝ) + 1 := lt_trans hn (by linarith)
          rw [div_le_iff₀ hn_pos, mul_comm]
          exact ((div_lt_iff₀ hdiff).mp hlt).le
        have h_real_le : Real.exp ε + 1 / ((n : ℝ) + 1) ≤ g θ := by linarith
        have h_enn : ENNReal.ofReal (Real.exp ε + 1 / ((n : ℝ) + 1)) ≤ f θ :=
          (ENNReal.ofReal_le_iff_le_toReal (by
            intro htop
            simp [g, f, htop] at hθ
            linarith [Real.exp_pos ε])).mpr h_real_le
        rw [ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
          ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_one,
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one] at h_enn
        exact h_enn
      refine measure_mono_null h_sub (measure_iUnion_null fun n ↦ ?_)
      let Bn : Set Θ := {θ | ENNReal.ofReal (Real.exp ε) + (1 : ℝ≥0∞) / (n + 1) ≤ f θ}
      have hBn_meas : MeasurableSet Bn := measurableSet_le measurable_const hf_meas
      have h1 : (ENNReal.ofReal (Real.exp ε) + (1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn ≤
          (ν : Measure Θ) Bn := by
        rw [← Measure.setLIntegral_rnDeriv hac Bn]
        have h_const : ∫⁻ _ in Bn, (ENNReal.ofReal (Real.exp ε) + (1 : ℝ≥0∞) / (n + 1))
            ∂(μ₀θ : Measure Θ) =
            (ENNReal.ofReal (Real.exp ε) + (1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn :=
          setLIntegral_const Bn _
        rw [← h_const]
        exact setLIntegral_mono' hBn_meas fun _ h ↦ h
      have h2 := h1.trans (hν.le_exp_mul hBn_meas)
      rw [add_mul] at h2
      have h_fin : ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) Bn ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h_term0 : ((1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn = 0 :=
        nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left h_fin).mp (h2.trans (by simp)))
      exact eq_zero_of_one_div_nat_mul_eq_zero h_term0
    have h_lower : (μ₀θ : Measure Θ) {θ | g θ < Real.exp (-ε)} = 0 := by
      have h_sub : {θ | g θ < Real.exp (-ε)} ⊆
          {θ | f θ = ⊤} ∪
            ⋃ n : ℕ, {θ | f θ + (1 : ℝ≥0∞) / (n + 1) ≤ ENNReal.ofReal (Real.exp (-ε))} := by
        intro θ hθ
        by_cases htop : f θ = ⊤
        · exact Or.inl htop
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hθ ⊢
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (Real.exp (-ε) - g θ))
          refine ⟨n, ?_⟩
          have hdiff : 0 < Real.exp (-ε) - g θ := sub_pos.mpr hθ
          have hn_pos : (0 : ℝ) < n + 1 := by positivity
          have h_inv : 1 / ((n : ℝ) + 1) ≤ Real.exp (-ε) - g θ := by
            have hlt : 1 / (Real.exp (-ε) - g θ) < (n : ℝ) + 1 := lt_trans hn (by linarith)
            rw [div_le_iff₀ hn_pos, mul_comm]
            exact ((div_lt_iff₀ hdiff).mp hlt).le
          have h_real_le : g θ + 1 / ((n : ℝ) + 1) ≤ Real.exp (-ε) := by linarith
          have h_eq_ofReal : f θ + (1 : ℝ≥0∞) / (n + 1) =
              ENNReal.ofReal (g θ + 1 / ((n : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal htop, ENNReal.ofReal_div_of_pos hn_pos,
              ENNReal.ofReal_one, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
              ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          rw [h_eq_ofReal]
          exact ENNReal.ofReal_le_ofReal h_real_le
      have h_top0 : (μ₀θ : Measure Θ) {θ | f θ = ⊤} = 0 := by
        rw [ae_iff] at hf_lt_top
        simpa only [not_lt, top_le_iff] using hf_lt_top
      refine measure_mono_null h_sub (measure_union_null h_top0 (measure_iUnion_null fun n ↦ ?_))
      let Bn : Set Θ := {θ | f θ + (1 : ℝ≥0∞) / (n + 1) ≤ ENNReal.ofReal (Real.exp (-ε))}
      have hBn_meas : MeasurableSet Bn :=
        measurableSet_le (hf_meas.add measurable_const) measurable_const
      have h1 : (ν : Measure Θ) Bn + ((1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn ≤
          ENNReal.ofReal (Real.exp (-ε)) * (μ₀θ : Measure Θ) Bn := by
        rw [← Measure.setLIntegral_rnDeriv hac Bn]
        have h_const : ∫⁻ _ in Bn, ((1 : ℝ≥0∞) / (n + 1)) ∂(μ₀θ : Measure Θ) =
            ((1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn :=
          setLIntegral_const Bn _
        have h_rhs : ∫⁻ _ in Bn, ENNReal.ofReal (Real.exp (-ε)) ∂(μ₀θ : Measure Θ) =
            ENNReal.ofReal (Real.exp (-ε)) * (μ₀θ : Measure Θ) Bn :=
          setLIntegral_const Bn _
        rw [← h_const, ← h_rhs, ← lintegral_add_left hf_meas]
        exact setLIntegral_mono' hBn_meas fun _ h ↦ h
      have h2 := (add_le_add_left (hν.exp_neg_mul_le hBn_meas) _).trans h1
      have h_fin : ENNReal.ofReal (Real.exp (-ε)) * (μ₀θ : Measure Θ) Bn ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h_term0 : ((1 : ℝ≥0∞) / (n + 1)) * (μ₀θ : Measure Θ) Bn = 0 :=
        nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left h_fin).mp (h2.trans (by simp)))
      exact eq_zero_of_one_div_nat_mul_eq_zero h_term0
    have hae_lo : ∀ᵐ θ ∂(μ₀θ : Measure Θ), ¬ g θ < Real.exp (-ε) := by
      rw [ae_iff]
      simpa only [not_not] using h_lower
    have hae_hi : ∀ᵐ θ ∂(μ₀θ : Measure Θ), ¬ Real.exp ε < g θ := by
      rw [ae_iff]
      simpa only [not_not] using h_upper
    filter_upwards [hae_lo, hae_hi] with θ hlo hhi
    exact ⟨not_lt.mp hlo, not_lt.mp hhi⟩
  have hg_bdd_above : IsBoundedUnder (· ≤ ·) (ae (μ₀θ : Measure Θ)) g :=
    ⟨Real.exp ε, by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.2⟩
  have hg_bdd_below : IsBoundedUnder (· ≥ ·) (ae (μ₀θ : Measure Θ)) g :=
    ⟨Real.exp (-ε), by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.1⟩
  have hg_cobdd_below : IsCoboundedUnder (· ≥ ·) (ae (μ₀θ : Measure Θ)) g :=
    ⟨Real.exp ε, fun a ha ↦ by
      have ha' : ∀ᵐ θ ∂(μ₀θ : Measure Θ), a ≤ g θ := ha
      have hae : ∀ᵐ θ ∂(μ₀θ : Measure Θ), a ≤ g θ ∧ g θ ≤ Real.exp ε :=
        ha'.and (h_ae_bounds.mono fun _ h ↦ h.2)
      obtain ⟨_, h1, h2⟩ := hae.exists
      exact h1.trans h2⟩
  have hg_cobdd_above : IsCoboundedUnder (· ≤ ·) (ae (μ₀θ : Measure Θ)) g :=
    ⟨Real.exp (-ε), fun a ha ↦ by
      have ha' : ∀ᵐ θ ∂(μ₀θ : Measure Θ), g θ ≤ a := ha
      have hae : ∀ᵐ θ ∂(μ₀θ : Measure Θ), Real.exp (-ε) ≤ g θ ∧ g θ ≤ a :=
        (h_ae_bounds.mono fun _ h ↦ h.1).and ha'
      obtain ⟨_, h1, h2⟩ := hae.exists
      exact h1.trans h2⟩
  have hm_ge : Real.exp (-ε) ≤ m_inf :=
    le_essInf_of_ae_le (Real.exp (-ε))
      (by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.1)
      hg_cobdd_below
  have hM_le : M_sup ≤ Real.exp ε :=
    essSup_le_of_ae_le (Real.exp ε)
      (by filter_upwards [h_ae_bounds] with θ hθ; exact hθ.2)
      hg_cobdd_above
  have hm_le_M : m_inf ≤ M_sup := by
    have hae_le : ∀ᵐ θ ∂(μ₀θ : Measure Θ), m_inf ≤ M_sup := by
      filter_upwards [ae_essInf_le (f := g) hg_bdd_below, ae_le_essSup (f := g) hg_bdd_above]
        with θ h1 h2
      exact h1.trans h2
    exact (hae_le.exists).choose_spec
  have hm_pos : 0 < m_inf := lt_of_lt_of_le (Real.exp_pos (-ε)) hm_ge
  have h_spread : M_sup ≤ Real.exp ε * m_inf := by
    by_contra h_gt
    push Not at h_gt
    set δ : ℝ := (M_sup - Real.exp ε * m_inf) / (2 * (Real.exp ε + 1))
    have hδ_pos : 0 < δ := by
      have hnum : 0 < M_sup - Real.exp ε * m_inf := sub_pos.mpr h_gt
      have hden : 0 < 2 * (Real.exp ε + 1) := by positivity
      exact div_pos hnum hden
    have h_sep : Real.exp ε * (m_inf + δ) < M_sup - δ := by
      have h_eq : (Real.exp ε + 1) * δ = (M_sup - Real.exp ε * m_inf) / 2 := by
        dsimp only [δ]
        field_simp
      have h_half : (M_sup - Real.exp ε * m_inf) / 2 < M_sup - Real.exp ε * m_inf :=
        half_lt_self (sub_pos.mpr h_gt)
      linarith
    let B₁ : Set Θ := {θ | g θ < m_inf + δ}
    let B₂ : Set Θ := {θ | M_sup - δ < g θ}
    have hB₁_meas : MeasurableSet B₁ := measurableSet_lt hg_meas measurable_const
    have hB₂_meas : MeasurableSet B₂ := measurableSet_lt measurable_const hg_meas
    have hB₁_pos : 0 < (μ₀θ : Measure Θ) B₁ :=
      pos_measure_lt_of_essInf_lt hg_cobdd_below (lt_add_of_pos_right m_inf hδ_pos)
    have hB₂_pos : 0 < (μ₀θ : Measure Θ) B₂ :=
      pos_measure_gt_of_lt_essSup hg_cobdd_above (sub_lt_self M_sup hδ_pos)
    have hν_B₁ : (ν : Measure Θ) B₁ ≤ ENNReal.ofReal (m_inf + δ) * (μ₀θ : Measure Θ) B₁ := by
      rw [← Measure.setLIntegral_rnDeriv hac B₁]
      have h_const : ∫⁻ _ in B₁, ENNReal.ofReal (m_inf + δ) ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal (m_inf + δ) * (μ₀θ : Measure Θ) B₁ :=
        setLIntegral_const B₁ _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB₁_meas ?_
      filter_upwards [hf_lt_top] with θ hfin hθ
      change f θ ≤ ENNReal.ofReal (m_inf + δ)
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hθ)
    have hν_B₂ : ENNReal.ofReal (M_sup - δ) * (μ₀θ : Measure Θ) B₂ ≤ (ν : Measure Θ) B₂ := by
      rw [← Measure.setLIntegral_rnDeriv hac B₂]
      have h_const : ∫⁻ _ in B₂, ENNReal.ofReal (M_sup - δ) ∂(μ₀θ : Measure Θ) =
          ENNReal.ofReal (M_sup - δ) * (μ₀θ : Measure Θ) B₂ :=
        setLIntegral_const B₂ _
      rw [← h_const]
      refine setLIntegral_mono_ae' hB₂_meas ?_
      filter_upwards [hf_lt_top] with θ hfin hθ
      change ENNReal.ofReal (M_sup - δ) ≤ f θ
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hθ)
    have h_ratio := hν B₂ B₁ hB₂_meas hB₁_meas
    have h_lhs : ENNReal.ofReal (M_sup - δ) * ((μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁) ≤
        (ν : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁ := by
      calc ENNReal.ofReal (M_sup - δ) * ((μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁)
          = (ENNReal.ofReal (M_sup - δ) * (μ₀θ : Measure Θ) B₂) * (μ₀θ : Measure Θ) B₁ := by ring
        _ ≤ (ν : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁ := by gcongr
    have h_rhs : ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₂ * (ν : Measure Θ) B₁) ≤
        ENNReal.ofReal (Real.exp ε * (m_inf + δ)) *
          ((μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁) := by
      calc ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₂ * (ν : Measure Θ) B₁)
          ≤ ENNReal.ofReal (Real.exp ε) *
              ((μ₀θ : Measure Θ) B₂ * (ENNReal.ofReal (m_inf + δ) * (μ₀θ : Measure Θ) B₁)) := by
            gcongr
        _ = (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (m_inf + δ)) *
              ((μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁) := by ring
        _ = ENNReal.ofReal (Real.exp ε * (m_inf + δ)) *
              ((μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have h_prod_pos : 0 < (μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁ :=
      ENNReal.mul_pos hB₂_pos.ne' hB₁_pos.ne'
    have h_prod_ne_top : (μ₀θ : Measure Θ) B₂ * (μ₀θ : Measure Θ) B₁ ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have h_cancel : ENNReal.ofReal (M_sup - δ) ≤ ENNReal.ofReal (Real.exp ε * (m_inf + δ)) :=
      (ENNReal.mul_le_mul_iff_left h_prod_pos.ne' h_prod_ne_top).mp
        (h_lhs.trans (h_ratio.trans h_rhs))
    have h_rhs_pos : 0 < Real.exp ε * (m_inf + δ) :=
      mul_pos (Real.exp_pos ε) (add_pos hm_pos hδ_pos)
    have h_real_le := (ENNReal.ofReal_le_ofReal_iff h_rhs_pos.le).mp h_cancel
    linarith
  have h_lint_1 : ∫⁻ θ, f θ ∂(μ₀θ : Measure Θ) = 1 := by
    have hs := Measure.setLIntegral_rnDeriv hac Set.univ
    simp only [Measure.restrict_univ, measure_univ] at hs
    exact hs
  refine ⟨h_ae_bounds, hm_ge, hm_le_M, hM_le, h_spread, ?_⟩
  intro hν_ne
  have hg_not_one : ¬ (g =ᵐ[(μ₀θ : Measure Θ)] 1) := by
    intro hg1
    apply hν_ne
    apply ProbabilityMeasure.toMeasure_injective
    have h_with : (μ₀θ : Measure Θ).withDensity f = (ν : Measure Θ) :=
      Measure.withDensity_rnDeriv_eq _ _ hac
    rw [← h_with]
    have hf1 : f =ᵐ[(μ₀θ : Measure Θ)] 1 := by
      filter_upwards [hg1, hf_lt_top] with θ hθ1 hfin
      have h_eq : f θ = ENNReal.ofReal (g θ) := (ENNReal.ofReal_toReal hfin.ne).symm
      rw [h_eq, hθ1, Pi.one_apply, Pi.one_apply, ENNReal.ofReal_one]
    rw [withDensity_congr_ae hf1, withDensity_one]
  have hm_lt1 : m_inf < 1 := by
    by_contra hm1
    push Not at hm1
    have hge1 : 1 ≤ᵐ[(μ₀θ : Measure Θ)] f := by
      filter_upwards [ae_essInf_le (f := g) hg_bdd_below, hf_lt_top] with θ hθ hfin
      have h1 : (1 : ℝ) ≤ g θ := hm1.trans hθ
      rw [Pi.one_apply, ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal h1
    have heq1 := ae_eq_one_of_one_le_of_lintegral_eq_one (μ₀θ : Measure Θ) hf_meas hge1 h_lint_1
    apply hg_not_one
    filter_upwards [heq1] with θ hθ
    simp [g, f, hθ]
  have hM_gt1 : 1 < M_sup := by
    by_contra hM1
    push Not at hM1
    have hle1 : f ≤ᵐ[(μ₀θ : Measure Θ)] 1 := by
      filter_upwards [ae_le_essSup (f := g) hg_bdd_above, hf_lt_top] with θ hθ hfin
      have h1 : g θ ≤ 1 := hθ.trans hM1
      rw [Pi.one_apply, ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal h1
    have heq1 := ae_eq_one_of_le_one_of_lintegral_eq_one (μ₀θ : Measure Θ) hf_meas hle1 h_lint_1
    apply hg_not_one
    filter_upwards [heq1] with θ hθ
    simp [g, f, hθ]
  have h_exp_neg_lt : Real.exp (-ε) < m_inf := by
    have h1 : 1 < Real.exp ε * m_inf := lt_of_lt_of_le hM_gt1 h_spread
    have h2 : Real.exp (-ε) * 1 < Real.exp (-ε) * (Real.exp ε * m_inf) :=
      mul_lt_mul_of_pos_left h1 (Real.exp_pos (-ε))
    have h3 : Real.exp (-ε) * (Real.exp ε * m_inf) = m_inf := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hM_lt_exp : M_sup < Real.exp ε :=
    lt_of_le_of_lt h_spread ((mul_lt_mul_of_pos_left hm_lt1 (Real.exp_pos ε)).trans_eq (mul_one _))
  exact ⟨h_exp_neg_lt, hm_lt1, hM_gt1, hM_lt_exp⟩

/-- The two-level dichotomy density (`pcs.tex` eq. `(2)` / `\label{prp_Dichotomy}`): assigns
uniformly elevated weight `e^ε / Z` on `E` and `1 / Z` on `Eᶜ`, where
`Z = e^ε · μ₀^θ(E) + (1 - μ₀^θ(E))`. -/
def dichotomyDensity {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) (E : Set Θ) (θ : Θ) : ℝ≥0∞ := by
  classical
  let pE : ℝ := (μ₀θ : Measure Θ).real E
  let Z : ℝ := Real.exp ε * pE + (1 - pE)
  exact ENNReal.ofReal ((if θ ∈ E then Real.exp ε else 1) / Z)

/-- Definitional unfolding of `dichotomyDensity`. -/
lemma dichotomyDensity_def {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) (E : Set Θ) [DecidablePred (· ∈ E)] (θ : Θ) :
    dichotomyDensity μ₀θ ε E θ =
      let pE : ℝ := (μ₀θ : Measure Θ).real E
      let Z : ℝ := Real.exp ε * pE + (1 - pE)
      ENNReal.ofReal ((if θ ∈ E then Real.exp ε else 1) / Z) := by
  dsimp only [dichotomyDensity]
  congr 2
  split_ifs <;> rfl

lemma measurable_dichotomyDensity {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) {E : Set Θ} (hE : MeasurableSet E) :
    Measurable (dichotomyDensity μ₀θ ε E) := by
  classical
  exact ENNReal.measurable_ofReal.comp
    ((Measurable.ite hE measurable_const measurable_const).div_const _)

lemma lintegral_dichotomyDensity_eq_one {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) {E : Set Θ} (hE : MeasurableSet E) :
    ∫⁻ θ, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) = 1 := by
  let pE : ℝ := (μ₀θ : Measure Θ).real E
  let Z : ℝ := Real.exp ε * pE + (1 - pE)
  have hpE_nonneg : 0 ≤ pE := ENNReal.toReal_nonneg
  have hpE_le1 : pE ≤ 1 := by
    simp [pE]
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    have h1 : 0 ≤ Real.exp ε * pE := mul_nonneg (Real.exp_nonneg _) hpE_nonneg
    have h2 : 0 ≤ 1 - pE := sub_nonneg.mpr hpE_le1
    by_cases hp0 : pE = 0
    · simp [hp0]
    · have hp_pos : 0 < pE := lt_of_le_of_ne hpE_nonneg (Ne.symm hp0)
      linarith [mul_pos (Real.exp_pos ε) hp_pos]
  have h_split : ∫⁻ θ, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      (∫⁻ θ in E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ)) +
        (∫⁻ θ in Eᶜ, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ)) :=
    (lintegral_add_compl _ hE).symm
  have h_on_E : ∫⁻ θ in E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) E := by
    have h_congr : ∀ θ ∈ E, dichotomyDensity μ₀θ ε E θ = ENNReal.ofReal (Real.exp ε / Z) := by
      intro θ hθ
      simp [dichotomyDensity, pE, Z, hθ]
    rw [setLIntegral_congr_fun hE h_congr, setLIntegral_const]
  have h_on_Ec : ∫⁻ θ in Eᶜ, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) Eᶜ := by
    have h_congr : ∀ θ ∈ Eᶜ, dichotomyDensity μ₀θ ε E θ = ENNReal.ofReal (1 / Z) := by
      intro θ hθ
      have hθ' : θ ∉ E := hθ
      simp [dichotomyDensity, pE, Z, hθ']
    rw [setLIntegral_congr_fun hE.compl h_congr, setLIntegral_const]
  rw [h_split, h_on_E, h_on_Ec]
  have hE_eq : (μ₀θ : Measure Θ) E = ENNReal.ofReal pE :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hEc_eq : (μ₀θ : Measure Θ) Eᶜ = ENNReal.ofReal (1 - pE) := by
    have hc := prob_compl_eq_one_sub (μ := (μ₀θ : Measure Θ)) hE
    rw [hc, hE_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpE_nonneg]
  rw [hE_eq, hEc_eq, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hZ_pos.le),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one hZ_pos.le),
    ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (Real.exp_nonneg _) hZ_pos.le) hpE_nonneg)
      (mul_nonneg (div_nonneg zero_le_one hZ_pos.le) (sub_nonneg.mpr hpE_le1))]
  have h_sum_one : (Real.exp ε / Z) * pE + (1 / Z) * (1 - pE) = 1 := by
    dsimp only [Z] at hZ_pos ⊢
    field_simp [hZ_pos.ne']
  rw [h_sum_one, ENNReal.ofReal_one]

/-- The two-level dichotomy posterior distribution `ν_E` (`pcs.tex` eq. `(2)` /
`\label{prp_Dichotomy}`). -/
def dichotomyPosterior {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) {E : Set Θ} (hE : MeasurableSet E) :
    ProbabilityMeasure Θ :=
  ⟨(μ₀θ : Measure Θ).withDensity (dichotomyDensity μ₀θ ε E),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_dichotomyDensity_eq_one μ₀θ ε hE⟩⟩

lemma dichotomyPosterior_apply {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) {E B : Set Θ}
    (hE : MeasurableSet E) (hB : MeasurableSet B) :
    (dichotomyPosterior μ₀θ ε hE : Measure Θ) B =
      let pE : ℝ := (μ₀θ : Measure Θ).real E
      let Z : ℝ := Real.exp ε * pE + (1 - pE)
      ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B ∩ E) +
        ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B \ E) := by
  let pE : ℝ := (μ₀θ : Measure Θ).real E
  let Z : ℝ := Real.exp ε * pE + (1 - pE)
  have hcoe : (dichotomyPosterior μ₀θ ε hE : Measure Θ) =
      (μ₀θ : Measure Θ).withDensity (dichotomyDensity μ₀θ ε E) := rfl
  rw [hcoe, withDensity_apply _ hB]
  have h_split : ∫⁻ θ in B, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      (∫⁻ θ in B ∩ E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ)) +
        (∫⁻ θ in B \ E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ)) := by
    have h_eq : (μ₀θ : Measure Θ).restrict B =
        ((μ₀θ : Measure Θ).restrict B).restrict E +
          ((μ₀θ : Measure Θ).restrict B).restrict Eᶜ :=
      (Measure.restrict_add_restrict_compl hE).symm
    rw [h_eq, lintegral_add_measure, Measure.restrict_restrict hE,
      Measure.restrict_restrict hE.compl, Set.inter_comm E B, Set.inter_comm Eᶜ B,
      ← Set.sdiff_eq]
  have h_on_BE : ∫⁻ θ in B ∩ E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B ∩ E) := by
    have h_congr : ∀ θ ∈ B ∩ E,
        dichotomyDensity μ₀θ ε E θ = ENNReal.ofReal (Real.exp ε / Z) := by
      intro θ hθ
      simp [dichotomyDensity, pE, Z, hθ.2]
    rw [setLIntegral_congr_fun (hB.inter hE) h_congr, setLIntegral_const]
  have h_on_BdE : ∫⁻ θ in B \ E, dichotomyDensity μ₀θ ε E θ ∂(μ₀θ : Measure Θ) =
      ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B \ E) := by
    have h_congr : ∀ θ ∈ B \ E,
        dichotomyDensity μ₀θ ε E θ = ENNReal.ofReal (1 / Z) := by
      intro θ hθ
      have hθ' : θ ∉ E := hθ.2
      simp [dichotomyDensity, pE, Z, hθ']
    rw [setLIntegral_congr_fun (hB.diff hE) h_congr, setLIntegral_const]
  rw [h_split, h_on_BE, h_on_BdE]

/-- **Proposition 2 (`\label{prp:ip-froniter}`, Sufficiency)**: for any `ε ≥ 0` and measurable
event `E` with `0 < μ₀^θ(E) < 1`, the two-level dichotomy posterior `dichotomyPosterior μ₀θ ε hE`
belongs to `inferentialPrivacyPosteriorSet μ₀θ ε` and is an extreme point of it (`pcs.tex`,
lines 491–498 & 711–715). -/
theorem dichotomyPosterior_mem_extremePoints {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) {ε : ℝ} (hε : 0 ≤ ε) {E : Set Θ} (hE : MeasurableSet E)
    (hE_pos : 0 < (μ₀θ : Measure Θ) E) (hE_lt1 : (μ₀θ : Measure Θ) E < 1) :
    dichotomyPosterior μ₀θ ε hE ∈ exPostExtremePoints (inferentialPrivacyPosteriorSet μ₀θ ε) := by
  let pE : ℝ := (μ₀θ : Measure Θ).real E
  let Z : ℝ := Real.exp ε * pE + (1 - pE)
  have hpE_pos : 0 < pE := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top _ _)
  have hpE_lt1 : pE < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top hE_lt1
    change ((μ₀θ : Measure Θ) E).toReal < 1
    simpa using h
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    have h1 : 0 < Real.exp ε * pE := mul_pos (Real.exp_pos ε) hpE_pos
    linarith
  have h_exp_ge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  let ν := dichotomyPosterior μ₀θ ε hE
  have hν_mem : ν ∈ inferentialPrivacyPosteriorSet μ₀θ ε := by
    intro B₁ B₂ hB₁ hB₂
    have h_ub : (ν : Measure Θ) B₁ ≤ ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) B₁ := by
      rw [dichotomyPosterior_apply μ₀θ ε hE hB₁]
      have h_le : ENNReal.ofReal (1 / Z) ≤ ENNReal.ofReal (Real.exp ε / Z) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h_exp_ge1 hZ_pos.le)
      calc ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B₁ ∩ E) +
              ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B₁ \ E)
          ≤ ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B₁ ∩ E) +
              ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B₁ \ E) := by gcongr
        _ = ENNReal.ofReal (Real.exp ε / Z) *
              ((μ₀θ : Measure Θ) (B₁ ∩ E) + (μ₀θ : Measure Θ) (B₁ \ E)) := by ring
        _ = ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) B₁ := by
            rw [measure_inter_add_sdiff B₁ hE]
    have h_lb : ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) B₂ ≤ (ν : Measure Θ) B₂ := by
      rw [dichotomyPosterior_apply μ₀θ ε hE hB₂]
      have h_le : ENNReal.ofReal (1 / Z) ≤ ENNReal.ofReal (Real.exp ε / Z) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h_exp_ge1 hZ_pos.le)
      calc ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) B₂
          = ENNReal.ofReal (1 / Z) *
              ((μ₀θ : Measure Θ) (B₂ ∩ E) + (μ₀θ : Measure Θ) (B₂ \ E)) := by
            rw [measure_inter_add_sdiff B₂ hE]
        _ = ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B₂ ∩ E) +
              ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B₂ \ E) := by ring
        _ ≤ ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) (B₂ ∩ E) +
              ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) (B₂ \ E) := by gcongr
    have h_scale : ENNReal.ofReal (Real.exp ε / Z) =
        ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 / Z) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_one_div]
    calc (ν : Measure Θ) B₁ * (μ₀θ : Measure Θ) B₂
        ≤ (ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) B₁) * (μ₀θ : Measure Θ) B₂ := by
          gcongr
      _ = ENNReal.ofReal (Real.exp ε) *
            ((μ₀θ : Measure Θ) B₁ * (ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) B₂)) := by
          rw [h_scale]
          ring
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) B₁ * (ν : Measure Θ) B₂) := by
          gcongr
  refine ⟨hν_mem, fun ν₁ hν₁ ν₂ hν₂ α hα0 hα1 h_comb ↦ ?_⟩
  have hEc_pos : 0 < (μ₀θ : Measure Θ) Eᶜ := by
    have hc := prob_compl_eq_one_sub (μ := (μ₀θ : Measure Θ)) hE
    rw [hc]
    exact tsub_pos_of_lt hE_lt1
  have hν_E : (ν : Measure Θ) E = ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) E := by
    dsimp only [ν]
    rw [dichotomyPosterior_apply μ₀θ ε hE hE]
    simp only [Set.inter_self, Set.sdiff_self, measure_empty, mul_zero, add_zero]
    rfl
  have hν_Ec : (ν : Measure Θ) Eᶜ = ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) Eᶜ := by
    dsimp only [ν]
    rw [dichotomyPosterior_apply μ₀θ ε hE hE.compl]
    have h1 : Eᶜ ∩ E = ∅ := Set.compl_inter_self E
    have h2 : Eᶜ \ E = Eᶜ := by ext x; simp
    rw [h1, h2]
    simp only [measure_empty, mul_zero, zero_add]
    rfl
  have h_le_E_of_ip : ∀ ν' : ProbabilityMeasure Θ,
      IsInferentialPrivacyPosterior μ₀θ ε ν' → (ν' : Measure Θ) E ≤ (ν : Measure Θ) E := by
    intro ν' hν'
    have h1 := hν' E Eᶜ hE hE.compl
    have h_scale : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 / Z) =
        ENNReal.ofReal (Real.exp ε / Z) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_one_div]
    have h_rhs : ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) E * (ν' : Measure Θ) Eᶜ) *
        ENNReal.ofReal (1 / Z) =
        (ν : Measure Θ) E * (ν' : Measure Θ) Eᶜ := by
      rw [hν_E, ← h_scale]
      ring
    have h_lhs : ((ν' : Measure Θ) E * (μ₀θ : Measure Θ) Eᶜ) * ENNReal.ofReal (1 / Z) =
        (ν' : Measure Θ) E * (ν : Measure Θ) Eᶜ := by
      rw [hν_Ec]
      ring
    have h_mul :
        (ν' : Measure Θ) E * (ν : Measure Θ) Eᶜ ≤ (ν : Measure Θ) E * (ν' : Measure Θ) Eᶜ := by
      rw [← h_lhs, ← h_rhs]
      gcongr
    have h_sum1 : (ν' : Measure Θ) E + (ν' : Measure Θ) Eᶜ = 1 :=
      (measure_add_measure_compl hE).trans measure_univ
    have h_sum2 : (ν : Measure Θ) E + (ν : Measure Θ) Eᶜ = 1 :=
      (measure_add_measure_compl hE).trans measure_univ
    have h_add : (ν' : Measure Θ) E * ((ν : Measure Θ) E + (ν : Measure Θ) Eᶜ) ≤
        (ν : Measure Θ) E * ((ν' : Measure Θ) E + (ν' : Measure Θ) Eᶜ) := by
      rw [mul_add, mul_add, add_comm ((ν' : Measure Θ) E * (ν : Measure Θ) E),
        add_comm ((ν : Measure Θ) E * (ν' : Measure Θ) E),
        mul_comm ((ν : Measure Θ) E) ((ν' : Measure Θ) E)]
      exact add_le_add_left h_mul _
    rw [h_sum1, h_sum2, mul_one, mul_one] at h_add
    exact h_add
  have hν₁_E_le : (ν₁ : Measure Θ) E ≤ (ν : Measure Θ) E := h_le_E_of_ip ν₁ hν₁
  have hν₂_E_le : (ν₂ : Measure Θ) E ≤ (ν : Measure Θ) E := h_le_E_of_ip ν₂ hν₂
  have h_comb_E : ENNReal.ofReal α * (ν₁ : Measure Θ) E +
      ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) E = (ν : Measure Θ) E := by
    have hc := congrArg (fun m : Measure Θ ↦ m E) h_comb
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hc
    exact hc.symm
  have h_eq_E_all : (ν₁ : Measure Θ) E = (ν : Measure Θ) E ∧
      (ν₂ : Measure Θ) E = (ν : Measure Θ) E := by
    have h_sum_α : ENNReal.ofReal α + ENNReal.ofReal (1 - α) = 1 := by
      rw [← ENNReal.ofReal_add hα0.le (sub_nonneg.mpr hα1.le), add_sub_cancel, ENNReal.ofReal_one]
    have h_id : ENNReal.ofReal α * (ν : Measure Θ) E +
        ENNReal.ofReal (1 - α) * (ν : Measure Θ) E = (ν : Measure Θ) E := by
      rw [← add_mul, h_sum_α, one_mul]
    have h_lt_contra : ∀ (a b : ℝ≥0∞),
        a ≤ (ν : Measure Θ) E → b ≤ (ν : Measure Θ) E →
        ENNReal.ofReal α * a + ENNReal.ofReal (1 - α) * b = (ν : Measure Θ) E →
        a = (ν : Measure Θ) E := by
      intro a b ha hb heq
      by_contra hne
      have hlt : a < (ν : Measure Θ) E := lt_of_le_of_ne ha hne
      have h1 : ENNReal.ofReal α * a < ENNReal.ofReal α * (ν : Measure Θ) E :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hlt
      have h2 : ENNReal.ofReal (1 - α) * b ≤ ENNReal.ofReal (1 - α) * (ν : Measure Θ) E := by
        gcongr
      have hsum_lt : ENNReal.ofReal α * a + ENNReal.ofReal (1 - α) * b < (ν : Measure Θ) E := by
        rw [← h_id]
        have h_ne_top : ENNReal.ofReal (1 - α) * b ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_top_of_le_ne_top (measure_ne_top _ _) hb)
        exact ENNReal.add_lt_add_of_lt_of_le h_ne_top h1 h2
      exact hsum_lt.ne heq
    refine ⟨h_lt_contra _ _ hν₁_E_le hν₂_E_le h_comb_E, ?_⟩
    rw [add_comm] at h_comb_E
    have h_id' : ENNReal.ofReal (1 - α) * (ν : Measure Θ) E +
        ENNReal.ofReal α * (ν : Measure Θ) E = (ν : Measure Θ) E := by
      rw [add_comm, h_id]
    by_contra hne
    have hlt : (ν₂ : Measure Θ) E < (ν : Measure Θ) E := lt_of_le_of_ne hν₂_E_le hne
    have h1 : ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) E <
        ENNReal.ofReal (1 - α) * (ν : Measure Θ) E :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)).ne'
        ENNReal.ofReal_ne_top hlt
    have h2 : ENNReal.ofReal α * (ν₁ : Measure Θ) E ≤ ENNReal.ofReal α * (ν : Measure Θ) E := by
      gcongr
    have hsum_lt : ENNReal.ofReal (1 - α) * (ν₂ : Measure Θ) E +
        ENNReal.ofReal α * (ν₁ : Measure Θ) E < (ν : Measure Θ) E := by
      rw [← h_id']
      exact ENNReal.add_lt_add_of_lt_of_le
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1 h2
    exact hsum_lt.ne h_comb_E
  have h_eq_of_E : ∀ ν' : ProbabilityMeasure Θ,
      IsInferentialPrivacyPosterior μ₀θ ε ν' → (ν' : Measure Θ) E = (ν : Measure Θ) E → ν' = ν := by
    intro ν' hν' hE_eq
    have hEc_eq : (ν' : Measure Θ) Eᶜ = (ν : Measure Θ) Eᶜ := by
      have h1 := prob_compl_eq_one_sub (μ := (ν' : Measure Θ)) hE
      have h2 := prob_compl_eq_one_sub (μ := (ν : Measure Θ)) hE
      rw [h1, h2, hE_eq]
    have hEc_ne_top : (μ₀θ : Measure Θ) Eᶜ ≠ ⊤ := measure_ne_top _ _
    have hE_ne_top : (μ₀θ : Measure Θ) E ≠ ⊤ := measure_ne_top _ _
    have h_sub_E : ∀ B : Set Θ, MeasurableSet B → B ⊆ E →
        (ν' : Measure Θ) B = (ν : Measure Θ) B := by
      intro B hB hBE
      have h_le_of_sub : ∀ C : Set Θ, MeasurableSet C → C ⊆ E →
          (ν' : Measure Θ) C ≤ (ν : Measure Θ) C := by
        intro C hC hCE
        have h1 := hν' C Eᶜ hC hE.compl
        rw [hEc_eq, hν_Ec] at h1
        have hC_eq : (ν : Measure Θ) C =
            ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) C := by
          dsimp only [ν]
          rw [dichotomyPosterior_apply μ₀θ ε hE hC]
          have hCE_eq : C ∩ E = C := Set.inter_eq_left.mpr hCE
          have hCdE_eq : C \ E = ∅ := Set.sdiff_eq_empty.mpr hCE
          rw [hCE_eq, hCdE_eq]
          simp only [measure_empty, mul_zero, add_zero]
          rfl
        have h_mul_scale : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 / Z) =
            ENNReal.ofReal (Real.exp ε / Z) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_one_div]
        have h_scale : ENNReal.ofReal (Real.exp ε) *
            ((μ₀θ : Measure Θ) C * (ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) Eᶜ)) =
            (ν : Measure Θ) C * (μ₀θ : Measure Θ) Eᶜ := by
          rw [hC_eq, ← h_mul_scale]
          ring
        rw [h_scale] at h1
        exact (ENNReal.mul_le_mul_iff_left hEc_pos.ne' hEc_ne_top).mp h1
      have h1 := h_le_of_sub B hB hBE
      have h2 := h_le_of_sub (E \ B) (hE.diff hB) Set.sdiff_subset
      have h_sum_ν' : (ν' : Measure Θ) B + (ν' : Measure Θ) (E \ B) = (ν' : Measure Θ) E :=
        (measure_add_sdiff hB.nullMeasurableSet E).trans (by rw [Set.union_eq_right.mpr hBE])
      have h_sum_ν : (ν : Measure Θ) B + (ν : Measure Θ) (E \ B) = (ν : Measure Θ) E :=
        (measure_add_sdiff hB.nullMeasurableSet E).trans (by rw [Set.union_eq_right.mpr hBE])
      by_contra hne
      have hlt : (ν' : Measure Θ) B < (ν : Measure Θ) B := lt_of_le_of_ne h1 hne
      have h_lt_sum := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt h2
      rw [h_sum_ν', h_sum_ν, hE_eq] at h_lt_sum
      exact h_lt_sum.ne rfl
    have h_sub_Ec : ∀ B : Set Θ, MeasurableSet B → B ⊆ Eᶜ →
        (ν' : Measure Θ) B = (ν : Measure Θ) B := by
      intro B hB hBEc
      have h_ge_of_sub : ∀ C : Set Θ, MeasurableSet C → C ⊆ Eᶜ →
          (ν : Measure Θ) C ≤ (ν' : Measure Θ) C := by
        intro C hC hCEc
        have h1 := hν' E C hE hC
        rw [hE_eq, hν_E] at h1
        have hC_eq : (ν : Measure Θ) C =
            ENNReal.ofReal (1 / Z) * (μ₀θ : Measure Θ) C := by
          dsimp only [ν]
          rw [dichotomyPosterior_apply μ₀θ ε hE hC]
          have hCE_eq : C ∩ E = ∅ := Set.disjoint_iff_inter_eq_empty.mp
            (Set.subset_compl_iff_disjoint_right.mp hCEc)
          have hCdE_eq : C \ E = C := by
            ext x
            simp only [Set.mem_sdiff, and_iff_left_iff_imp]
            intro hx hxE
            exact hCEc hx hxE
          rw [hCE_eq, hCdE_eq]
          simp only [measure_empty, mul_zero, zero_add]
          rfl
        have h_mul_scale : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 / Z) =
            ENNReal.ofReal (Real.exp ε / Z) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_one_div]
        have h_lhs : (ENNReal.ofReal (Real.exp ε / Z) * (μ₀θ : Measure Θ) E) * (μ₀θ : Measure Θ) C =
            ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) E * (ν : Measure Θ) C) := by
          rw [hC_eq, ← h_mul_scale]
          ring
        rw [h_lhs] at h1
        have h_pos_fac : ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) E ≠ 0 :=
          mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos ε)).ne' hE_pos.ne'
        have h_top_fac : ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) E ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne_top
        have h_assoc1 : ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) E * (ν : Measure Θ) C) =
            (ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) E) * (ν : Measure Θ) C := by ring
        have h_assoc2 : ENNReal.ofReal (Real.exp ε) * ((μ₀θ : Measure Θ) E * (ν' : Measure Θ) C) =
            (ENNReal.ofReal (Real.exp ε) * (μ₀θ : Measure Θ) E) * (ν' : Measure Θ) C := by ring
        rw [h_assoc1, h_assoc2] at h1
        exact (ENNReal.mul_le_mul_iff_right h_pos_fac h_top_fac).mp h1
      have h1 := h_ge_of_sub B hB hBEc
      have h2 := h_ge_of_sub (Eᶜ \ B) (hE.compl.diff hB) Set.sdiff_subset
      have h_sum_ν' : (ν' : Measure Θ) B + (ν' : Measure Θ) (Eᶜ \ B) = (ν' : Measure Θ) Eᶜ :=
        (measure_add_sdiff hB.nullMeasurableSet Eᶜ).trans (by rw [Set.union_eq_right.mpr hBEc])
      have h_sum_ν : (ν : Measure Θ) B + (ν : Measure Θ) (Eᶜ \ B) = (ν : Measure Θ) Eᶜ :=
        (measure_add_sdiff hB.nullMeasurableSet Eᶜ).trans (by rw [Set.union_eq_right.mpr hBEc])
      by_contra hne
      have hlt : (ν : Measure Θ) B < (ν' : Measure Θ) B := lt_of_le_of_ne h1 (Ne.symm hne)
      have h_lt_sum := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt h2
      rw [h_sum_ν, h_sum_ν', hEc_eq] at h_lt_sum
      exact h_lt_sum.ne rfl
    apply ProbabilityMeasure.toMeasure_injective
    ext B hB
    rw [← measure_inter_add_sdiff (μ := (ν' : Measure Θ)) B hE,
      ← measure_inter_add_sdiff (μ := (ν : Measure Θ)) B hE,
      h_sub_E (B ∩ E) (hB.inter hE) Set.inter_subset_right,
      h_sub_Ec (B \ E) (hB.diff hE) (by rw [Set.sdiff_eq]; exact Set.inter_subset_right)]
  exact ⟨h_eq_of_E ν₁ hν₁ h_eq_E_all.1, h_eq_of_E ν₂ hν₂ h_eq_E_all.2⟩

end InferentialPrivacy

end Papers.arxiv_2511_21196
