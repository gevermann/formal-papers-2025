/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.SurvivalRecurrence
public import Papers.arxiv_2503_09766.BetaTailAsymptotics
public import Papers.arxiv_2503_09766.GeomDisp
public import Papers.arxiv_2503_09766.BetaWitness
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Phase Transition for the Beta-Distributed Frog Model on `ℤ`

This module proves the phase transition theorems for the Beta frog model
`FM(ℤ, 𝒢_π, η)` with `π ~ Beta(α, β)` (`arXiv:2503.09766`,
`beta-ressubmissao_SPA-02Out.tex`), together with the infinite-mean
boundary remark, the recurrence phase-diagram corollaries via Theorem 1.7, and concrete joint
non-vacuity checks on the canonical product space `BetaFrogSpace`.

## Main declarations

- **Beta tail bridge**:
  - `betaFrog_rightDisp_tail_mul_eq`
- **Extinction and survival phase transition (Theorems 1.4 and 1.5)**:
  - `betaFrog_extinction`: Theorem 1.4 (`\label{teo:>1}`), `P(survives) = 0` for `β > 1 / 2` and
    `E(η_0) < ∞`.
  - `betaFrog_survives_of_lt_half`: Theorem 1.5 (`\label{teo:<0.5}`), case `0 < β < 1 / 2`.
  - `betaFrog_survives_of_eq_half_crit`: Theorem 1.5 (`\label{teo:<0.5}`), case `β = 1 / 2` and
    `α > α_0(E(η_0))`.
  - `betaFrog_survives`: unified Theorem 1.5 (`\label{teo:<0.5}`).
  - `betaFrog_critAlpha_eq_zero_of_infinite_mean`, `betaFrog_survives_of_eq_half_infinite_mean`:
    infinite-mean boundary remark (`α_0(∞) = 0`).
- **Beta phase-diagram recurrence corollaries (line 228)**:
  - `betaFrog_rootVisits_eq_survival`
  - `betaFrog_not_recurrent_of_gt_half`
  - `betaFrog_recurrent_and_cond_rootVisits`
- **Concrete joint non-vacuity witnesses**:
  - `betaFrogMeasure_extinction_witness`
  - `betaFrogMeasure_lt_half_survives_witness`
  - `betaFrogMeasure_half_finite_mean_survives_witness`
  - `betaFrogMeasure_half_heavyTail_survives_witness`
  - `betaFrogMeasure_lt_half_recurrent_witness`
  - `betaFrogMeasure_half_finite_mean_recurrent_witness`

## Source correspondence

- Theorem 1.4 (`\label{teo:>1}`, `beta-ressubmissao_SPA-02Out.tex`, lines 165–168 & 390–426):
  `betaFrog_extinction`.
- Theorem 1.5 (`\label{teo:<0.5}`, `beta-ressubmissao_SPA-02Out.tex`, lines 170–180 & 428–466):
  `betaFrog_survives_of_lt_half`, `betaFrog_survives_of_eq_half_crit`, `betaFrog_survives`.
- Infinite-mean boundary remark (`beta-ressubmissao_SPA-02Out.tex`, line 182):
  `betaFrog_critAlpha_eq_zero_of_infinite_mean`, `betaFrog_survives_of_eq_half_infinite_mean`.
- Beta recurrence phase diagram (`beta-ressubmissao_SPA-02Out.tex`, line 228):
  `betaFrog_rootVisits_eq_survival`, `betaFrog_not_recurrent_of_gt_half`,
  `betaFrog_recurrent_and_cond_rootVisits`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Beta displacement tail identity and particle-mean helpers -/

/-- Exact `ℝ≥0∞` identity expressing `n * P(D^→_{0,0} ≥ n)` as `ENNReal.ofReal` of the real
Beta integral `n * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β`. -/
theorem betaFrog_rightDisp_tail_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β) (n : ℕ) :
    (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} =
      ENNReal.ofReal ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) :=
    isProbabilityMeasureBeta hbeta.alpha_pos hbeta.beta_pos
  have hae_nonneg : ∀ᵐ p ∂betaMeasure α β, 0 ≤ frogRightTailBase p ^ n := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with p hp
    exact pow_nonneg (frogRightTailBase_nonneg hp.1.le hp.2.le) n
  have hint : Integrable (fun p : ℝ ↦ frogRightTailBase p ^ n) (betaMeasure α β) := by
    have hm : Measurable fun p : ℝ ↦ frogRightTailBase p ^ n := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with p hp
    have h0 : 0 ≤ frogRightTailBase p ^ n :=
      pow_nonneg (frogRightTailBase_nonneg hp.1.le hp.2.le) n
    have h1 : frogRightTailBase p ^ n ≤ 1 :=
      pow_le_one₀ (frogRightTailBase_nonneg hp.1.le hp.2.le)
        (frogRightTailBase_le_one hp.1.le hp.2.le)
    rw [Real.norm_of_nonneg h0]
    exact h1
  rw [betaFrog_rightDisp_tail hbeta n, ← ofReal_integral_eq_lintegral_ofReal hint hae_nonneg,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

private lemma lintegral_eta_ne_zero_of_prob_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → ℕ} (hη : Measurable η)
    (hη0 : P {ω | η ω = 0} < 1) :
    (∫⁻ ω, (η ω : ℝ≥0∞) ∂P) ≠ 0 := by
  intro hE0
  have hae : ∀ᵐ ω ∂P, η ω = 0 :=
    ((lintegral_eq_zero_iff (Measurable.of_discrete.comp hη)).mp hE0).mono fun ω hω ↦
      Nat.cast_eq_zero.mp hω
  rw [ae_iff] at hae
  have hcompl : {a : Ω | ¬ η a = 0} = (η ⁻¹' {0})ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub (hη (measurableSet_singleton 0)),
    tsub_eq_zero_iff_le] at hae
  exact hη0.not_ge hae

private lemma prob_eta_zero_lt_one_of_lintegral_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → ℕ} (hη : Measurable η)
    (hE : (∫⁻ ω, (η ω : ℝ≥0∞) ∂P) ≠ 0) :
    P {ω | η ω = 0} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun h1 ↦ hE ?_
  have hnull : P {ω | η ω ≠ 0} = 0 := by
    change P (η ⁻¹' {0})ᶜ = 0
    rw [prob_compl_eq_one_sub (hη (measurableSet_singleton 0)),
      show P (η ⁻¹' {0}) = 1 from h1, tsub_self]
  have hae : ∀ᵐ ω ∂P, (η ω : ℝ≥0∞) = 0 := by
    rw [ae_iff]
    simpa [Nat.cast_eq_zero] using hnull
  exact (lintegral_eq_zero_iff (Measurable.of_discrete.comp hη)).mpr hae

/-! ### Phase transition theorems for the Beta frog model -/

/-- Almost sure extinction of the Beta frog model for `β > 1 / 2` and finite particle-count mean
`E(η_0) < ∞`. -/
theorem betaFrog_extinction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hβ : 1 / 2 < β) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤) :
    P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0 := by
  by_cases hE0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = 0
  · exact frogProcess_survives_zero_of_expectation_zero hbeta.toIsFrogProcess hE0
  refine frogProcess_survives_zero_of_limsup_lt hbeta.toIsFrogProcess hE_fin ?_
  have hrhs_pos : 0 < (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) :=
    ENNReal.div_pos one_ne_zero (ENNReal.mul_ne_top (by simp) hE_fin)
  have hupper_tendsto :
      Tendsto (fun n : ℕ ↦
          2 * ENNReal.ofReal ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β))
        atTop (nhds 0) := by
    have htend :=
      tendsto_natCast_mul_integral_frogRightTailBase_pow_betaMeasure hbeta.alpha_pos hβ
    have hreal : Tendsto
        (fun n : ℕ ↦ 2 * ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β))
        atTop (nhds 0) := by
      simpa only [mul_zero] using htend.const_mul 2
    have henn :
        Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal
            (2 * ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β)))
          atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    refine henn.congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hle : ∀ n : ℕ,
      (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0} ≤
        2 * ENNReal.ofReal ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β) := by
    intro n
    calc
      (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}
          ≤ (n : ℝ≥0∞) * (2 * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0}) := by
            gcongr
            exact frogProcess_maxDisp_tail_le_two_mul hbeta.toIsFrogProcess 0 0 n
      _ = 2 * ((n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0}) := by ring
      _ = 2 * ENNReal.ofReal ((n : ℝ) * ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β) := by
            rw [betaFrog_rightDisp_tail_mul_eq hbeta n]
  have htend_max :
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0})
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun _ ↦ zero_le) hle
  rw [htend_max.limsup_eq]
  exact hrhs_pos

/-- Positive-probability survival of the Beta frog model when `P(η_0 = 0) < 1` and `β < 1 / 2`.
-/
theorem betaFrog_survives_of_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hη0 : P {ω | η ω 0 = 0} < 1) (hβ : β < 1 / 2) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  let _ : IsProbabilityMeasure P := hbeta.isProbabilityMeasure
  have hE_ne0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ 0 :=
    lintegral_eta_ne_zero_of_prob_zero_lt_one (hbeta.measurable_η 0) hη0
  refine frogProcess_pos_survives_of_lt_liminf hbeta.toIsFrogProcess ?_
  have hlim_top :
      Filter.liminf (fun n : ℕ ↦
          (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0})
        Filter.atTop = ⊤ := by
    simp_rw [betaFrog_rightDisp_tail_mul_eq hbeta]
    exact liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_eq_top
      hbeta.alpha_pos hbeta.beta_pos hβ
  rw [hlim_top]
  exact ENNReal.div_lt_top ENNReal.one_ne_top hE_ne0

/-- Positive-probability survival of the Beta frog model at the critical exponent `β = 1 / 2` when
`P(η_0 = 0) < 1` and `frogBetaCritAlpha (E(η_0)) < α`. -/
theorem betaFrog_survives_of_eq_half_crit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hη0 : P {ω | η ω 0 = 0} < 1) (hβ : β = 1 / 2)
    (hα : frogBetaCritAlpha (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) < α) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  subst hβ
  let _ : IsProbabilityMeasure P := hbeta.isProbabilityMeasure
  have hE_ne0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ 0 :=
    lintegral_eta_ne_zero_of_prob_zero_lt_one (hbeta.measurable_η 0) hη0
  refine frogProcess_pos_survives_of_lt_liminf hbeta.toIsFrogProcess ?_
  simp_rw [betaFrog_rightDisp_tail_mul_eq hbeta]
  rw [one_div]
  exact inv_lt_liminf_ennreal_natCast_mul_integral_frogRightTailBase_pow_betaMeasure_half
    hE_ne0 hα

/-- Unified survival theorem for the Beta frog model when `P(η_0 = 0) < 1` and either `β < 1 / 2`
or `β = 1 / 2` with `frogBetaCritAlpha (E(η_0)) < α`. -/
theorem betaFrog_survives {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hη0 : P {ω | η ω 0 = 0} < 1)
    (hreg : β < 1 / 2 ∨ (β = 1 / 2 ∧ frogBetaCritAlpha (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) < α)) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  rcases hreg with hβ | ⟨hβ, hα⟩
  · exact betaFrog_survives_of_lt_half hbeta hη0 hβ
  · exact betaFrog_survives_of_eq_half_crit hbeta hη0 hβ hα

/-- When `E(η_0) = ∞`, the critical shape parameter `frogBetaCritAlpha (E(η_0))` vanishes. -/
theorem betaFrog_critAlpha_eq_zero_of_infinite_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ}
    (hE_top : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = ⊤) :
    frogBetaCritAlpha (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = 0 := by
  rw [hE_top, frogBetaCritAlpha_top]

/-- When `E(η_0) = ∞`, the Beta frog model survives at `β = 1 / 2` for every `α > 0`. -/
theorem betaFrog_survives_of_eq_half_infinite_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hβ : β = 1 / 2) (hE_top : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = ⊤) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  let _ : IsProbabilityMeasure P := hbeta.isProbabilityMeasure
  have hE_ne0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ 0 := by
    rw [hE_top]
    exact ENNReal.top_ne_zero
  have hη0 : P {ω | η ω 0 = 0} < 1 :=
    prob_eta_zero_lt_one_of_lintegral_ne_zero (hbeta.measurable_η 0) hE_ne0
  have hα : frogBetaCritAlpha (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) < α := by
    rw [betaFrog_critAlpha_eq_zero_of_infinite_mean hE_top]
    exact hbeta.alpha_pos
  exact betaFrog_survives_of_eq_half_crit hbeta hη0 hβ hα

/-! ### Beta phase-diagram recurrence corollaries -/

/-- For a Beta frog model with `E(η_0) < ∞`, the recurrence and survival probabilities agree. -/
theorem betaFrog_rootVisits_eq_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤) :
    P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} =
      P {ω | FrogSurvives (η ω) (L ω) (S ω)} :=
  frogProcess_rootVisits_eq_survival hbeta.toIsFrogProcess hE_fin

/-- In the subcritical regime `β > 1 / 2` with `E(η_0) < ∞`, the Beta frog model is not
recurrent. -/
theorem betaFrog_not_recurrent_of_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hβ : 1 / 2 < β) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤) :
    ¬ IsFrogRecurrent P η L S :=
  not_isFrogRecurrent_of_survival_zero (betaFrog_extinction hbeta hβ hE_fin)

/-- In the supercritical Beta survival regime with `E(η_0) < ∞`, the Beta frog model is recurrent
and visits vertex `0` infinitely often almost surely conditioned on survival. -/
theorem betaFrog_recurrent_and_cond_rootVisits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (hη0 : P {ω | η ω 0 = 0} < 1) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hreg : β < 1 / 2 ∨ (β = 1 / 2 ∧ frogBetaCritAlpha (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) < α)) :
    IsFrogRecurrent P η L S ∧
      (ProbabilityTheory.cond P {ω | FrogSurvives (η ω) (L ω) (S ω)})
        {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} = 1 :=
  have hsurv := betaFrog_survives hbeta hη0 hreg
  ⟨frogProcess_recurrent_of_survives_pos hbeta.toIsFrogProcess hE_fin hsurv,
    frogProcess_cond_rootVisits_of_survives hbeta.toIsFrogProcess hE_fin hsurv⟩

/-! ### Concrete joint non-vacuity checks on `BetaFrogSpace` -/

/-- Extinction witness on `BetaFrogSpace` at `α = 1`, `β = 1`, and deterministic `η ≡ 1`. -/
theorem betaFrogMeasure_extinction_witness :
    betaFrogMeasure 1 1 (Measure.dirac 1)
      {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)} = 0 := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure zero_lt_one zero_lt_one (Measure.dirac 1)
  have hE_fin :
      (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure 1 1 (Measure.dirac 1)) ≠ ⊤ := by
    rw [lintegral_betaFrogEta_diracOne zero_lt_one zero_lt_one]
    exact ENNReal.one_ne_top
  exact betaFrog_extinction hbeta (by norm_num) hE_fin

/-- Survival witness on `BetaFrogSpace` for `β < 1 / 2` at `α = 1`, `β = 1 / 4`, `η ≡ 1`. -/
theorem betaFrogMeasure_lt_half_survives_witness :
    0 < betaFrogMeasure 1 (1 / 4) (Measure.dirac 1)
      {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)} := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (Measure.dirac 1)
  have hη0 := prob_betaFrogEta_zero_diracOne_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  exact betaFrog_survives_of_lt_half hbeta hη0 (by norm_num)

/-- Survival witness on `BetaFrogSpace` at `β = 1 / 2`, `α = 2 > α_0(1)`, `η ≡ 1`. -/
theorem betaFrogMeasure_half_finite_mean_survives_witness :
    0 < betaFrogMeasure 2 (1 / 2) (Measure.dirac 1)
      {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)} := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure two_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (Measure.dirac 1)
  have hη0 := prob_betaFrogEta_zero_diracOne_lt_one two_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hα :
      frogBetaCritAlpha
        (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure 2 (1 / 2) (Measure.dirac 1)) < 2 := by
    rw [lintegral_betaFrogEta_diracOne two_pos (by norm_num)]
    exact frogBetaCritAlpha_one_lt_two
  exact betaFrog_survives_of_eq_half_crit hbeta hη0 rfl hα

/-- Survival witness on `BetaFrogSpace` at `β = 1 / 2`, `α = 1`, and heavy-tailed `η`. -/
theorem betaFrogMeasure_half_heavyTail_survives_witness :
    0 < betaFrogMeasure 1 (1 / 2) heavyTailNatMeasure
      {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)} := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) heavyTailNatMeasure
  have hη0 := prob_betaFrogEta_zero_heavyTail_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_top := lintegral_betaFrogEta_heavyTail zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  exact betaFrog_survives hbeta hη0
    (Or.inr ⟨rfl, by
      rw [betaFrog_critAlpha_eq_zero_of_infinite_mean hE_top]
      exact zero_lt_one⟩)

/-- Recurrence witness on `BetaFrogSpace` at `α = 1`, `β = 1 / 4`, `η ≡ 1`. -/
theorem betaFrogMeasure_lt_half_recurrent_witness :
    IsFrogRecurrent (betaFrogMeasure 1 (1 / 4) (Measure.dirac 1))
        betaFrogEta betaFrogLifetime betaFrogWalk ∧
      (ProbabilityTheory.cond (betaFrogMeasure 1 (1 / 4) (Measure.dirac 1))
          {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)})
        {ω | frogRootVisits (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω) = ⊤} =
        1 := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (Measure.dirac 1)
  have hη0 := prob_betaFrogEta_zero_diracOne_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  have hE_fin :
      (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure 1 (1 / 4) (Measure.dirac 1)) ≠ ⊤ := by
    rw [lintegral_betaFrogEta_diracOne zero_lt_one (by norm_num)]
    exact ENNReal.one_ne_top
  exact betaFrog_recurrent_and_cond_rootVisits hbeta hη0 hE_fin (Or.inl (by norm_num))

/-- Recurrence witness on `BetaFrogSpace` at `α = 2 > α_0(1)`, `β = 1 / 2`, `η ≡ 1`. -/
theorem betaFrogMeasure_half_finite_mean_recurrent_witness :
    IsFrogRecurrent (betaFrogMeasure 2 (1 / 2) (Measure.dirac 1))
        betaFrogEta betaFrogLifetime betaFrogWalk ∧
      (ProbabilityTheory.cond (betaFrogMeasure 2 (1 / 2) (Measure.dirac 1))
          {ω | FrogSurvives (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω)})
        {ω | frogRootVisits (betaFrogEta ω) (betaFrogLifetime ω) (betaFrogWalk ω) = ⊤} =
        1 := by
  have hbeta := isBetaFrogProcess_betaFrogMeasure two_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (Measure.dirac 1)
  have hη0 := prob_betaFrogEta_zero_diracOne_lt_one two_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_fin :
      (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure 2 (1 / 2) (Measure.dirac 1)) ≠ ⊤ := by
    rw [lintegral_betaFrogEta_diracOne two_pos (by norm_num)]
    exact ENNReal.one_ne_top
  have hα :
      frogBetaCritAlpha
        (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure 2 (1 / 2) (Measure.dirac 1)) < 2 := by
    rw [lintegral_betaFrogEta_diracOne two_pos (by norm_num)]
    exact frogBetaCritAlpha_one_lt_two
  exact betaFrog_recurrent_and_cond_rootVisits hbeta hη0 hE_fin (Or.inr ⟨rfl, hα⟩)

end Papers.arxiv_2503_09766
