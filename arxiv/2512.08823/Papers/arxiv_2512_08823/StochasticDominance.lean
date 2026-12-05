module

/- Source paper attribution (adapted work):
   Adapted from: Elena Kulinskaya and David C. Hoaglin, "Point and interval estimators of a
   changepoint in stochastical dominance between two distributions", arXiv:2512.08823,
   https://arxiv.org/abs/2512.08823. Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.Probability.Distributions.Affine

/-!
# First-Order and Interval Stochastic Dominance for Location-Scale Families

This module formalizes Sections 1 and 2 of Elena Kulinskaya and David C. Hoaglin,
*"Point and interval estimators of a changepoint in stochastical dominance between two
distributions"* (`arXiv:2512.08823`, `stoch_dominance.tex`,
lines 86--131).

## Main declarations

* `Papers.arxiv_2512_08823.pooledSampleVariance`,
  `Papers.arxiv_2512_08823.standardizedMeanDiff`: pooled two-sample variance and standardized
  mean difference (SMD).
* `Papers.arxiv_2512_08823.FirstOrderStochDom`,
  `Papers.arxiv_2512_08823.IntervalStochDom`: first-order stochastic dominance and
  interval-restricted stochastic dominance for real random variables.
* `Papers.arxiv_2512_08823.firstOrderStochDom_iff_isStochasticallyDominated`,
  `Papers.arxiv_2512_08823.prob_gt_eq_one_sub_cdf`: measure-theoretic and CDF characterizations
  of first-order stochastic dominance.
* `Papers.arxiv_2512_08823.locationScaleChangepoint`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_swap`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_add_const`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_const_mul`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_eq_iff`,
  `Papers.arxiv_2512_08823.locationScale_zscore_le_iff_of_gt`,
  `Papers.arxiv_2512_08823.locationScale_zscore_le_iff_of_lt`: changepoint `A` where the
  survival probabilities of two location-scale distributions cross.
* `Papers.arxiv_2512_08823.lemma1_part1`, `Papers.arxiv_2512_08823.lemma1_part2`,
  `Papers.arxiv_2512_08823.lemma1_part3`,
  `Papers.arxiv_2512_08823.prob_gt_eq_at_changepoint`,
  `Papers.arxiv_2512_08823.lemma1_part2_iff_of_strictMono`,
  `Papers.arxiv_2512_08823.lemma1_part3_iff_of_strictMono`, and their `HasLaw`
  affine-pushforward corollaries (`Papers.arxiv_2512_08823.lemma1_part1_of_hasLaw`,
  `Papers.arxiv_2512_08823.lemma1_part2_of_hasLaw`,
  `Papers.arxiv_2512_08823.lemma1_part3_of_hasLaw`,
  `Papers.arxiv_2512_08823.prob_gt_eq_at_changepoint_of_hasLaw`): complete classification of
  stochastic ordering for location-scale families.
* `Papers.arxiv_2512_08823.example_changepoint_eq_one`,
  `Papers.arxiv_2512_08823.example_gaussian_intervalStochDom`,
  `Papers.arxiv_2512_08823.example_gaussian_strict_at_two`,
  `Papers.arxiv_2512_08823.example_gaussian_equal_scale_stochDom`,
  `Papers.arxiv_2512_08823.example_gaussian_gt_scale_intervalStochDom`: Section 2
  normal-distribution examples and concrete Gaussian non-vacuity witnesses.

## Source correspondence

* `Section 1` (`stoch_dominance.tex`, lines 88--91):
  `Papers.arxiv_2512_08823.standardizedMeanDiff`,
  `Papers.arxiv_2512_08823.pooledSampleVariance`,
  `Papers.arxiv_2512_08823.pooledSampleVariance_nonneg`,
  `Papers.arxiv_2512_08823.pooledSampleVariance_pos`,
  `Papers.arxiv_2512_08823.min_le_pooledSampleVariance`,
  `Papers.arxiv_2512_08823.pooledSampleVariance_le_max`.
* `\label{sec:stochastic}` and `\label{eq:FSD}`
  (`stoch_dominance.tex`, lines 100--108):
  `Papers.arxiv_2512_08823.FirstOrderStochDom`,
  `Papers.arxiv_2512_08823.IntervalStochDom`,
  `Papers.arxiv_2512_08823.intervalStochDom_univ_iff`,
  `Papers.arxiv_2512_08823.IntervalStochDom.mono`,
  `Papers.arxiv_2512_08823.FirstOrderStochDom.refl`,
  `Papers.arxiv_2512_08823.FirstOrderStochDom.trans`,
  `Papers.arxiv_2512_08823.IntervalStochDom.refl`,
  `Papers.arxiv_2512_08823.IntervalStochDom.trans`,
  `Papers.arxiv_2512_08823.prob_gt_eq_one_sub_cdf`,
  `Papers.arxiv_2512_08823.firstOrderStochDom_iff_isStochasticallyDominated`.
* `\label{lemma}` (`stoch_dominance.tex`, lines 110--124):
  `Papers.arxiv_2512_08823.locationScaleChangepoint`,
  `Papers.arxiv_2512_08823.lemma1_part1`,
  `Papers.arxiv_2512_08823.lemma1_part2`,
  `Papers.arxiv_2512_08823.lemma1_part3`,
  `Papers.arxiv_2512_08823.prob_gt_eq_at_changepoint`,
  `Papers.arxiv_2512_08823.lemma1_part2_iff_of_strictMono`,
  `Papers.arxiv_2512_08823.lemma1_part3_iff_of_strictMono`.
* Section 2 Gaussian example (`stoch_dominance.tex`, line 126):
  `Papers.arxiv_2512_08823.example_changepoint_eq_one`,
  `Papers.arxiv_2512_08823.example_gaussian_intervalStochDom`,
  `Papers.arxiv_2512_08823.example_gaussian_strict_at_two`,
  `Papers.arxiv_2512_08823.example_gaussian_strict_reversal_at_zero`,
  `Papers.arxiv_2512_08823.example_gaussian_not_firstOrderStochDom`,
  `Papers.arxiv_2512_08823.example_gaussian_equal_scale_stochDom`,
  `Papers.arxiv_2512_08823.example_gaussian_gt_scale_intervalStochDom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_08823

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-! ### Pooled sample variance and standardized mean difference -/

section EffectSize

/-- Pooled two-sample variance `((n₁ - 1) * s₁² + (n₂ - 1) * s₂²) / (n₁ + n₂ - 2)` for two
groups of sizes `n₁, n₂` and sample variances `s₁Sq, s₂Sq`. -/
noncomputable def pooledSampleVariance (n₁ n₂ : ℕ) (s₁Sq s₂Sq : ℝ) : ℝ :=
  (((n₁ : ℝ) - 1) * s₁Sq + ((n₂ : ℝ) - 1) * s₂Sq) / ((n₁ : ℝ) + n₂ - 2)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.pooledSampleVariance`. -/
theorem pooledSampleVariance_def :
    pooledSampleVariance = fun (n₁ n₂ : ℕ) (s₁Sq s₂Sq : ℝ) ↦
      (((n₁ : ℝ) - 1) * s₁Sq + ((n₂ : ℝ) - 1) * s₂Sq) / ((n₁ : ℝ) + n₂ - 2) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.pooledSampleVariance`. -/
@[simp, grind =]
theorem pooledSampleVariance_apply (n₁ n₂ : ℕ) (s₁Sq s₂Sq : ℝ) :
    pooledSampleVariance n₁ n₂ s₁Sq s₂Sq =
      (((n₁ : ℝ) - 1) * s₁Sq + ((n₂ : ℝ) - 1) * s₂Sq) / ((n₁ : ℝ) + n₂ - 2) :=
  (rfl)

/-- Symmetry of `Papers.arxiv_2512_08823.pooledSampleVariance` under swapping the two
groups. -/
theorem pooledSampleVariance_comm (n₁ n₂ : ℕ) (s₁Sq s₂Sq : ℝ) :
    pooledSampleVariance n₁ n₂ s₁Sq s₂Sq = pooledSampleVariance n₂ n₁ s₂Sq s₁Sq := by
  simp only [pooledSampleVariance_apply]
  ring

private lemma pooledSampleVariance_weights_pos {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) :
    0 < (n₁ : ℝ) - 1 ∧ 0 < (n₂ : ℝ) - 1 ∧ 0 < (n₁ : ℝ) + n₂ - 2 := by
  have h1 : (1 : ℝ) < n₁ := Nat.one_lt_cast.mpr hn₁
  have h2 : (1 : ℝ) < n₂ := Nat.one_lt_cast.mpr hn₂
  exact ⟨sub_pos.mpr h1, sub_pos.mpr h2, by linarith⟩

/-- Nonnegativity of `Papers.arxiv_2512_08823.pooledSampleVariance` when `1 < n₁`, `1 < n₂`,
and `s₁Sq, s₂Sq ≥ 0`. -/
theorem pooledSampleVariance_nonneg {n₁ n₂ : ℕ} {s₁Sq s₂Sq : ℝ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq) : 0 ≤ pooledSampleVariance n₁ n₂ s₁Sq s₂Sq := by
  obtain ⟨hw₁, hw₂, hden⟩ := pooledSampleVariance_weights_pos hn₁ hn₂
  rw [pooledSampleVariance_apply]
  exact div_nonneg (add_nonneg (mul_nonneg hw₁.le hs₁) (mul_nonneg hw₂.le hs₂)) hden.le

/-- Positivity of `Papers.arxiv_2512_08823.pooledSampleVariance` when `1 < n₁`, `1 < n₂`, and
`s₁Sq, s₂Sq > 0`. -/
theorem pooledSampleVariance_pos {n₁ n₂ : ℕ} {s₁Sq s₂Sq : ℝ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    (hs₁ : 0 < s₁Sq) (hs₂ : 0 < s₂Sq) : 0 < pooledSampleVariance n₁ n₂ s₁Sq s₂Sq := by
  obtain ⟨hw₁, hw₂, hden⟩ := pooledSampleVariance_weights_pos hn₁ hn₂
  rw [pooledSampleVariance_apply]
  exact div_pos (add_pos (mul_pos hw₁ hs₁) (mul_pos hw₂ hs₂)) hden

/-- Lower bound on `Papers.arxiv_2512_08823.pooledSampleVariance` by `min s₁Sq s₂Sq` when
`1 < n₁` and `1 < n₂`. -/
theorem min_le_pooledSampleVariance {n₁ n₂ : ℕ} {s₁Sq s₂Sq : ℝ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) :
    min s₁Sq s₂Sq ≤ pooledSampleVariance n₁ n₂ s₁Sq s₂Sq := by
  obtain ⟨hw₁, hw₂, hden⟩ := pooledSampleVariance_weights_pos hn₁ hn₂
  rw [pooledSampleVariance_apply, le_div_iff₀ hden]
  have hm₁ := mul_le_mul_of_nonneg_left (min_le_left s₁Sq s₂Sq) hw₁.le
  have hm₂ := mul_le_mul_of_nonneg_left (min_le_right s₁Sq s₂Sq) hw₂.le
  linarith

/-- Upper bound on `Papers.arxiv_2512_08823.pooledSampleVariance` by `max s₁Sq s₂Sq` when
`1 < n₁` and `1 < n₂`. -/
theorem pooledSampleVariance_le_max {n₁ n₂ : ℕ} {s₁Sq s₂Sq : ℝ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) :
    pooledSampleVariance n₁ n₂ s₁Sq s₂Sq ≤ max s₁Sq s₂Sq := by
  obtain ⟨hw₁, hw₂, hden⟩ := pooledSampleVariance_weights_pos hn₁ hn₂
  rw [pooledSampleVariance_apply, div_le_iff₀ hden]
  have hm₁ := mul_le_mul_of_nonneg_left (le_max_left s₁Sq s₂Sq) hw₁.le
  have hm₂ := mul_le_mul_of_nonneg_left (le_max_right s₁Sq s₂Sq) hw₂.le
  linarith

/-- When both sample variances equal `sSq` and `1 < n₁`, `1 < n₂`, the pooled sample variance
equals `sSq`. -/
theorem pooledSampleVariance_self {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) (sSq : ℝ) :
    pooledSampleVariance n₁ n₂ sSq sSq = sSq :=
  le_antisymm (by simpa using pooledSampleVariance_le_max hn₁ hn₂ (s₁Sq := sSq) (s₂Sq := sSq))
    (by simpa using min_le_pooledSampleVariance hn₁ hn₂ (s₁Sq := sSq) (s₂Sq := sSq))

/-- Standardized mean difference `(μ₂ - μ₁) / σ` between group means `μ₁, μ₂` relative to a scale
parameter `σ`. -/
noncomputable def standardizedMeanDiff (μ₁ μ₂ σ : ℝ) : ℝ :=
  (μ₂ - μ₁) / σ

/-- Function-level unfolding of `Papers.arxiv_2512_08823.standardizedMeanDiff`. -/
theorem standardizedMeanDiff_def :
    standardizedMeanDiff = fun μ₁ μ₂ σ ↦ (μ₂ - μ₁) / σ :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.standardizedMeanDiff`. -/
@[simp, grind =]
theorem standardizedMeanDiff_apply (μ₁ μ₂ σ : ℝ) :
    standardizedMeanDiff μ₁ μ₂ σ = (μ₂ - μ₁) / σ :=
  (rfl)

/-- The standardized mean difference vanishes whenever the two group means are equal. -/
theorem standardizedMeanDiff_self (μ σ : ℝ) :
    standardizedMeanDiff μ μ σ = 0 := by
  simp [standardizedMeanDiff_apply]

end EffectSize

/-! ### First-order stochastic dominance and interval stochastic dominance -/

section StochDom

/-- First-order stochastic dominance `X₁ ≼ X₂`: for every real threshold `A`,
`P₁(X₁ > A) ≤ P₂(X₂ > A)`. -/
def FirstOrderStochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) : Prop :=
  ∀ A : ℝ, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω}

/-- Unfolding of `Papers.arxiv_2512_08823.FirstOrderStochDom`. -/
theorem firstOrderStochDom_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ =
      (∀ A : ℝ, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω}) :=
  (rfl)

/-- Characterization of `Papers.arxiv_2512_08823.FirstOrderStochDom` by pointwise upper-tail
inequalities. -/
@[simp, grind =]
theorem firstOrderStochDom_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ ↔
      ∀ A : ℝ, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω} :=
  Iff.rfl

/-- Interval-restricted first-order stochastic dominance `X₁ ≼_S X₂`: for every `A ∈ S`,
`P₁(X₁ > A) ≤ P₂(X₂ > A)`. -/
def IntervalStochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) (S : Set ℝ) : Prop :=
  ∀ A ∈ S, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω}

/-- Unfolding of `Papers.arxiv_2512_08823.IntervalStochDom`. -/
theorem intervalStochDom_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) (S : Set ℝ) :
    IntervalStochDom P₁ X₁ P₂ X₂ S =
      (∀ A ∈ S, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω}) :=
  (rfl)

/-- Characterization of `Papers.arxiv_2512_08823.IntervalStochDom` by upper-tail inequalities
on `S`. -/
@[simp, grind =]
theorem intervalStochDom_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) (S : Set ℝ) :
    IntervalStochDom P₁ X₁ P₂ X₂ S ↔
      ∀ A ∈ S, P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω} :=
  Iff.rfl

/-- Interval stochastic dominance on `Set.univ` coincides with global first-order stochastic
dominance. -/
theorem intervalStochDom_univ_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (X₂ : Ω₂ → ℝ) :
    IntervalStochDom P₁ X₁ P₂ X₂ Set.univ ↔ FirstOrderStochDom P₁ X₁ P₂ X₂ := by
  simp

/-- Antitonicity of `Papers.arxiv_2512_08823.IntervalStochDom` in the threshold set `S`. -/
theorem IntervalStochDom.mono {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X₁ : Ω₁ → ℝ} {P₂ : Measure Ω₂} {X₂ : Ω₂ → ℝ} {S T : Set ℝ}
    (h : IntervalStochDom P₁ X₁ P₂ X₂ T) (hST : S ⊆ T) :
    IntervalStochDom P₁ X₁ P₂ X₂ S :=
  fun A hA ↦ h A (hST hA)

/-- Global first-order stochastic dominance implies interval stochastic dominance on every set
`S : Set ℝ`. -/
theorem FirstOrderStochDom.intervalStochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {X₁ : Ω₁ → ℝ} {P₂ : Measure Ω₂} {X₂ : Ω₂ → ℝ}
    (h : FirstOrderStochDom P₁ X₁ P₂ X₂) (S : Set ℝ) :
    IntervalStochDom P₁ X₁ P₂ X₂ S :=
  fun A _ ↦ h A

/-- Reflexivity of `Papers.arxiv_2512_08823.FirstOrderStochDom`. -/
protected theorem FirstOrderStochDom.refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) : FirstOrderStochDom P X P X :=
  fun _ ↦ le_rfl

/-- Transitivity of `Papers.arxiv_2512_08823.FirstOrderStochDom`. -/
protected theorem FirstOrderStochDom.trans {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] {P₁ : Measure Ω₁} {X₁ : Ω₁ → ℝ}
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → ℝ} {P₃ : Measure Ω₃} {X₃ : Ω₃ → ℝ}
    (h₁₂ : FirstOrderStochDom P₁ X₁ P₂ X₂) (h₂₃ : FirstOrderStochDom P₂ X₂ P₃ X₃) :
    FirstOrderStochDom P₁ X₁ P₃ X₃ :=
  fun A ↦ (h₁₂ A).trans (h₂₃ A)

/-- Reflexivity of `Papers.arxiv_2512_08823.IntervalStochDom`. -/
protected theorem IntervalStochDom.refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (S : Set ℝ) : IntervalStochDom P X P X S :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `Papers.arxiv_2512_08823.IntervalStochDom` on a common threshold set
`S`. -/
protected theorem IntervalStochDom.trans {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] {P₁ : Measure Ω₁} {X₁ : Ω₁ → ℝ}
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → ℝ} {P₃ : Measure Ω₃} {X₃ : Ω₃ → ℝ} {S : Set ℝ}
    (h₁₂ : IntervalStochDom P₁ X₁ P₂ X₂ S) (h₂₃ : IntervalStochDom P₂ X₂ P₃ X₃ S) :
    IntervalStochDom P₁ X₁ P₃ X₃ S :=
  fun A hA ↦ (h₁₂ A hA).trans (h₂₃ A hA)

/-- Upper-tail probability `P(X > A)` expressed via the cumulative distribution function of the
law `P.map X`: `P.real {ω | A < X ω} = 1 - cdf (P.map X) A`. -/
theorem prob_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (A : ℝ) :
    P.real {ω | A < X ω} = 1 - cdf (P.map X) A := by
  rw [show {ω | A < X ω} = X ⁻¹' Set.Ioi A from rfl,
    ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Equivalence between `Papers.arxiv_2512_08823.FirstOrderStochDom` for random variables and
`ProbabilityTheory.IsStochasticallyDominated` for their pushforward laws on `ℝ`. -/
theorem firstOrderStochDom_iff_isStochasticallyDominated {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ ↔ IsStochasticallyDominated (P₁.map X₁) (P₂.map X₂) := by
  rw [firstOrderStochDom_iff, isStochasticallyDominated_iff_Ioi_le]
  refine forall_congr' fun A ↦ ?_
  rw [show {ω | A < X₁ ω} = X₁ ⁻¹' Set.Ioi A from rfl,
    show {ω | A < X₂ ω} = X₂ ⁻¹' Set.Ioi A from rfl,
    ← map_measureReal_apply_of_aemeasurable hX₁ measurableSet_Ioi,
    ← map_measureReal_apply_of_aemeasurable hX₂ measurableSet_Ioi,
    measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]

/-- CDF characterization of `Papers.arxiv_2512_08823.FirstOrderStochDom`. -/
theorem firstOrderStochDom_iff_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ ↔ ∀ A : ℝ, cdf (P₂.map X₂) A ≤ cdf (P₁.map X₁) A := by
  rw [firstOrderStochDom_iff_isStochasticallyDominated hX₁ hX₂,
    isStochasticallyDominated_iff_cdf_le]

/-- CDF characterization of `Papers.arxiv_2512_08823.IntervalStochDom` on a threshold set
`S`. -/
theorem intervalStochDom_iff_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    (S : Set ℝ) :
    IntervalStochDom P₁ X₁ P₂ X₂ S ↔ ∀ A ∈ S, cdf (P₂.map X₂) A ≤ cdf (P₁.map X₁) A := by
  rw [intervalStochDom_iff]
  refine forall₂_congr fun A _ ↦ ?_
  rw [prob_gt_eq_one_sub_cdf hX₁ A, prob_gt_eq_one_sub_cdf hX₂ A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end StochDom

/-! ### Location-scale changepoint -/

section Changepoint

/-- Threshold value `μ₂ + (μ₁ - μ₂) / (1 - σ₁ / σ₂)` where the standardized scores
`(A - μ₁) / σ₁` and `(A - μ₂) / σ₂` coincide whenever `σ₁ ≠ σ₂`. -/
noncomputable def locationScaleChangepoint (μ₁ σ₁ μ₂ σ₂ : ℝ) : ℝ :=
  μ₂ + (μ₁ - μ₂) / (1 - σ₁ / σ₂)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.locationScaleChangepoint`. -/
theorem locationScaleChangepoint_def :
    locationScaleChangepoint = fun μ₁ σ₁ μ₂ σ₂ ↦ μ₂ + (μ₁ - μ₂) / (1 - σ₁ / σ₂) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.locationScaleChangepoint`. -/
@[simp, grind =]
theorem locationScaleChangepoint_apply (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ = μ₂ + (μ₁ - μ₂) / (1 - σ₁ / σ₂) :=
  (rfl)

private lemma locationScaleChangepoint_eq_div {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (hne : σ₁ ≠ σ₂) :
    locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ = (μ₁ * σ₂ - μ₂ * σ₁) / (σ₂ - σ₁) := by
  have hden : 1 - σ₁ / σ₂ ≠ 0 := by
    intro h
    apply hne
    have h1 : σ₁ / σ₂ = 1 := by linarith
    exact (div_eq_one_iff_eq hσ₂).mp h1
  have hsub : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [locationScaleChangepoint_apply]
  field_simp
  ring

/-- Symmetry of `Papers.arxiv_2512_08823.locationScaleChangepoint` under swapping the two
location-scale parameter pairs when `0 < σ₁`, `0 < σ₂`, and `σ₁ ≠ σ₂`. -/
theorem locationScaleChangepoint_swap {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) :
    locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ = locationScaleChangepoint μ₂ σ₂ μ₁ σ₁ := by
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hne, locationScaleChangepoint_eq_div hσ₁.ne' hne.symm]
  have h1 : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : σ₁ - σ₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Translation equivariance of `Papers.arxiv_2512_08823.locationScaleChangepoint`. -/
theorem locationScaleChangepoint_add_const (μ₁ σ₁ μ₂ σ₂ c : ℝ) :
    locationScaleChangepoint (μ₁ + c) σ₁ (μ₂ + c) σ₂ =
      locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ + c := by
  simp only [locationScaleChangepoint_apply]
  ring

/-- Positive scaling equivariance of `Papers.arxiv_2512_08823.locationScaleChangepoint`. -/
theorem locationScaleChangepoint_const_mul (μ₁ σ₁ μ₂ σ₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    locationScaleChangepoint (c * μ₁) (c * σ₁) (c * μ₂) (c * σ₂) =
      c * locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ := by
  simp only [locationScaleChangepoint_apply, mul_div_mul_left _ _ hc.ne']
  ring

/-- When both locations equal `μ`, `Papers.arxiv_2512_08823.locationScaleChangepoint` equals
`μ`. -/
theorem locationScaleChangepoint_eq_self_of_mean_eq (μ σ₁ σ₂ : ℝ) :
    locationScaleChangepoint μ σ₁ μ σ₂ = μ := by
  simp [locationScaleChangepoint_apply]

/-- Equality of standardized coordinates `(A - μ₂) / σ₂ = (A - μ₁) / σ₁` characterizes the
location-scale changepoint `A = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂` when `0 < σ₁`, `0 < σ₂`,
and `σ₁ ≠ σ₂`. -/
theorem locationScaleChangepoint_eq_iff {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) (A : ℝ) :
    (A - μ₂) / σ₂ = (A - μ₁) / σ₁ ↔ A = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ := by
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hne, div_eq_div_iff hσ₂.ne' hσ₁.ne',
    eq_div_iff (sub_ne_zero.mpr hne.symm)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < σ₂ < σ₁`, the standardized inequality `(A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁` holds if and
only if `A ≤ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem locationScale_zscore_le_iff_of_gt {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (A : ℝ) :
    (A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁ ↔ A ≤ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ := by
  have hσ₁ : 0 < σ₁ := hσ₂.trans hσ
  have hsub : 0 < σ₁ - σ₂ := sub_pos.mpr hσ
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hσ.ne', div_le_div_iff₀ hσ₂ hσ₁,
    show (μ₁ * σ₂ - μ₂ * σ₁) / (σ₂ - σ₁) = (μ₂ * σ₁ - μ₁ * σ₂) / (σ₁ - σ₂) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring,
    le_div_iff₀ hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < σ₁ < σ₂`, the standardized inequality `(A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁` holds if and
only if `locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ ≤ A`. -/
theorem locationScale_zscore_le_iff_of_lt {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (A : ℝ) :
    (A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁ ↔ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ ≤ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hsub : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hσ.ne, div_le_div_iff₀ hσ₂ hσ₁,
    div_le_iff₀ hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict standardized inequality characterization for `0 < σ₂ < σ₁`. -/
theorem locationScale_zscore_lt_iff_of_gt {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (A : ℝ) :
    (A - μ₂) / σ₂ < (A - μ₁) / σ₁ ↔ A < locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ := by
  have hσ₁ : 0 < σ₁ := hσ₂.trans hσ
  have hsub : 0 < σ₁ - σ₂ := sub_pos.mpr hσ
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hσ.ne', div_lt_div_iff₀ hσ₂ hσ₁,
    show (μ₁ * σ₂ - μ₂ * σ₁) / (σ₂ - σ₁) = (μ₂ * σ₁ - μ₁ * σ₂) / (σ₁ - σ₂) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring,
    lt_div_iff₀ hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict standardized inequality characterization for `0 < σ₁ < σ₂`. -/
theorem locationScale_zscore_lt_iff_of_lt {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (A : ℝ) :
    (A - μ₂) / σ₂ < (A - μ₁) / σ₁ ↔ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hsub : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  rw [locationScaleChangepoint_eq_div hσ₂.ne' hσ.ne, div_lt_div_iff₀ hσ₂ hσ₁,
    div_lt_iff₀ hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Changepoint

/-! ### Main location-scale stochastic dominance classification -/

section LocationScaleLemma

private lemma prob_gt_le_prob_gt_iff_cdf {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (A : ℝ) :
    P₁.real {ω | A < X₁ ω} ≤ P₂.real {ω | A < X₂ ω} ↔
      F ((A - μ₂) / σ₂) ≤ F ((A - μ₁) / σ₁) := by
  rw [prob_gt_eq_one_sub_cdf hX₁ A, prob_gt_eq_one_sub_cdf hX₂ A, hF₁ A, hF₂ A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma prob_gt_lt_prob_gt_iff_cdf {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (A : ℝ) :
    P₁.real {ω | A < X₁ ω} < P₂.real {ω | A < X₂ ω} ↔
      F ((A - μ₂) / σ₂) < F ((A - μ₁) / σ₁) := by
  rw [prob_gt_eq_one_sub_cdf hX₁ A, prob_gt_eq_one_sub_cdf hX₂ A, hF₁ A, hF₂ A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma cdf_map_of_hasLaw_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (μ₀.map fun z ↦ μ + σ * z) P) (x : ℝ) :
    cdf (P.map X) x = cdf μ₀ ((x - μ) / σ) := by
  rw [hX.map_eq, TauCeti.Probability.cdf_map_affine_of_pos hσ x]

/-- For two location-scale random variables with common base CDF `F` (`IsCdf F`) and equal positive
scale `σ₁ = σ₂`, first-order stochastic dominance `X₁ ≼ X₂` holds if and only if `μ₁ ≤ μ₂`. -/
theorem lemma1_part1 {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF : IsCdf F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ = σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ ↔ μ₁ ≤ μ₂ := by
  subst hσ
  rw [firstOrderStochDom_iff_cdf_le hX₁ hX₂]
  constructor
  · intro hle
    by_contra! hlt
    have hd : 0 < (μ₁ - μ₂) / σ₁ := div_pos (sub_pos.mpr hlt) hσ₁
    obtain ⟨a, ha⟩ :=
      eventually_atBot.mp
        (hF.tendsto_atBot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨b, hb⟩ :=
      eventually_atTop.mp
        (hF.tendsto_atTop.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hFa : F a < 1 / 2 := ha a le_rfl
    have hFb : 1 / 2 < F b := hb b le_rfl
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ((μ₁ - μ₂) / σ₁))
    have hstep : ∀ y : ℝ, F (y + (μ₁ - μ₂) / σ₁) ≤ F y := fun y ↦ by
      have hxy := hle (μ₁ + σ₁ * y)
      rw [hF₁, hF₂] at hxy
      have harg₁ : (μ₁ + σ₁ * y - μ₁) / σ₁ = y := by
        field_simp [hσ₁.ne']
        ring
      have harg₂ : (μ₁ + σ₁ * y - μ₂) / σ₁ = y + (μ₁ - μ₂) / σ₁ := by
        field_simp [hσ₁.ne']
        ring
      rwa [harg₁, harg₂] at hxy
    have hiter : ∀ k : ℕ, F (a + (k : ℝ) * ((μ₁ - μ₂) / σ₁)) ≤ F a := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hadd : a + ((k + 1 : ℕ) : ℝ) * ((μ₁ - μ₂) / σ₁) =
            (a + (k : ℝ) * ((μ₁ - μ₂) / σ₁)) + (μ₁ - μ₂) / σ₁ := by
          push_cast
          ring
        rw [hadd]
        exact (hstep _).trans ih
    have hba : b ≤ a + (n : ℝ) * ((μ₁ - μ₂) / σ₁) := by
      have hmul : b - a < (n : ℝ) * ((μ₁ - μ₂) / σ₁) := (div_lt_iff₀ hd).mp hn
      linarith
    have hcontra : 1 / 2 < F a := hFb.trans_le ((hF.monotone hba).trans (hiter n))
    linarith
  · intro hμ A
    rw [hF₁ A, hF₂ A]
    exact hF.monotone (div_le_div_of_nonneg_right (sub_le_sub_left hμ A) hσ₁.le)

/-- For two location-scale random variables with common base CDF `F` (`IsCdf F`) and `0 < σ₂ < σ₁`,
`X₁` is interval-stochastically dominated by `X₂` on `(-∞, A]` and `X₂` is interval-stochastically
dominated by `X₁` on `[A, ∞)` (and hence on `(-∞, A]ᶜ`), where
`A = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part2_Iic_and_Ici {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF : IsCdf F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) := by
  constructor
  · intro A hA
    rw [prob_gt_le_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A]
    exact hF.monotone ((locationScale_zscore_le_iff_of_gt hσ₂ hσ A).mpr hA)
  · intro A hA
    rw [prob_gt_le_prob_gt_iff_cdf hX₂ hX₁ hF₂ hF₁ A]
    have hsw : locationScaleChangepoint μ₂ σ₂ μ₁ σ₁ = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ :=
      locationScaleChangepoint_swap hσ₂ (hσ₂.trans hσ) hσ.ne
    exact hF.monotone ((locationScale_zscore_le_iff_of_lt hσ₂ hσ A).mpr (hsw ▸ hA))

/-- For two location-scale random variables with common base CDF `F` (`IsCdf F`) and `0 < σ₂ < σ₁`,
`X₁` is interval-stochastically dominated by `X₂` on `A = (-∞, A_cp]` and `X₂` is
interval-stochastically dominated by `X₁` on `Aᶜ`, where
`A_cp = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part2 {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF : IsCdf F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂))ᶜ := by
  have ⟨h1, h2⟩ := lemma1_part2_Iic_and_Ici hX₁ hX₂ hF hσ₂ hσ hF₁ hF₂
  refine ⟨h1, h2.mono ?_⟩
  rw [Set.compl_Iic]
  exact Set.Ioi_subset_Ici_self

/-- For two location-scale random variables with common base CDF `F` (`IsCdf F`) and `0 < σ₁ < σ₂`,
`X₁` is interval-stochastically dominated by `X₂` on `[A, ∞)` and `X₂` is interval-stochastically
dominated by `X₁` on `(-∞, A]`, where `A = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part3_Ici_and_Iic {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF : IsCdf F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) := by
  constructor
  · intro A hA
    rw [prob_gt_le_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A]
    exact hF.monotone ((locationScale_zscore_le_iff_of_lt hσ₁ hσ A).mpr hA)
  · intro A hA
    rw [prob_gt_le_prob_gt_iff_cdf hX₂ hX₁ hF₂ hF₁ A]
    have hsw : locationScaleChangepoint μ₂ σ₂ μ₁ σ₁ = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ :=
      locationScaleChangepoint_swap (hσ₁.trans hσ) hσ₁ hσ.ne.symm
    exact hF.monotone ((locationScale_zscore_le_iff_of_gt hσ₁ hσ A).mpr (hsw ▸ hA))

/-- For two location-scale random variables with common base CDF `F` (`IsCdf F`) and `0 < σ₁ < σ₂`,
`X₁` is interval-stochastically dominated by `X₂` on `A = [A_cp, ∞)` and `X₂` is
interval-stochastically dominated by `X₁` on `Aᶜ`, where
`A_cp = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part3 {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF : IsCdf F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂))ᶜ := by
  have ⟨h1, h2⟩ := lemma1_part3_Ici_and_Iic hX₁ hX₂ hF hσ₁ hσ hF₁ hF₂
  refine ⟨h1, h2.mono ?_⟩
  rw [Set.compl_Ici]
  exact Set.Iio_subset_Iic_self

/-- At the changepoint `A = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂` (`0 < σ₁`, `0 < σ₂`, `σ₁ ≠ σ₂`),
the survival probabilities coincide: `P₂(X₂ > A) = P₁(X₁ > A)`. -/
theorem prob_gt_eq_at_changepoint {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hne : σ₁ ≠ σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) :
    P₂.real {ω | locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < X₂ ω} =
      P₁.real {ω | locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < X₁ ω} := by
  rw [prob_gt_eq_one_sub_cdf hX₂, prob_gt_eq_one_sub_cdf hX₁, hF₂, hF₁,
    (locationScaleChangepoint_eq_iff hσ₁ hσ₂ hne _).mpr rfl]

/-- Exact characterization of interval stochastic dominance when `0 < σ₂ < σ₁` and `F` is strictly
increasing: `IntervalStochDom P₁ X₁ P₂ X₂ S ↔ S ⊆ Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)`
and `IntervalStochDom P₂ X₂ P₁ X₁ S ↔ S ⊆ Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)`. -/
theorem lemma1_part2_iff_of_strictMono {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF_strict : StrictMono F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (S : Set ℝ) :
    (IntervalStochDom P₁ X₁ P₂ X₂ S ↔ S ⊆ Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      (IntervalStochDom P₂ X₂ P₁ X₁ S ↔ S ⊆ Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) := by
  have hsw : locationScaleChangepoint μ₂ σ₂ μ₁ σ₁ = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ :=
    locationScaleChangepoint_swap hσ₂ (hσ₂.trans hσ) hσ.ne
  constructor
  · refine forall₂_congr fun A _ ↦ ?_
    rw [prob_gt_le_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A, hF_strict.le_iff_le,
      locationScale_zscore_le_iff_of_gt hσ₂ hσ A, Set.mem_Iic]
  · refine forall₂_congr fun A _ ↦ ?_
    rw [prob_gt_le_prob_gt_iff_cdf hX₂ hX₁ hF₂ hF₁ A, hF_strict.le_iff_le,
      locationScale_zscore_le_iff_of_lt hσ₂ hσ A, hsw, Set.mem_Ici]

/-- Exact characterization of interval stochastic dominance when `0 < σ₁ < σ₂` and `F` is strictly
increasing: `IntervalStochDom P₁ X₁ P₂ X₂ S ↔ S ⊆ Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)`
and `IntervalStochDom P₂ X₂ P₁ X₁ S ↔ S ⊆ Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)`. -/
theorem lemma1_part3_iff_of_strictMono {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF_strict : StrictMono F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (S : Set ℝ) :
    (IntervalStochDom P₁ X₁ P₂ X₂ S ↔ S ⊆ Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      (IntervalStochDom P₂ X₂ P₁ X₁ S ↔ S ⊆ Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) := by
  have hsw : locationScaleChangepoint μ₂ σ₂ μ₁ σ₁ = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ :=
    locationScaleChangepoint_swap (hσ₁.trans hσ) hσ₁ hσ.ne.symm
  constructor
  · refine forall₂_congr fun A _ ↦ ?_
    rw [prob_gt_le_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A, hF_strict.le_iff_le,
      locationScale_zscore_le_iff_of_lt hσ₁ hσ A, Set.mem_Ici]
  · refine forall₂_congr fun A _ ↦ ?_
    rw [prob_gt_le_prob_gt_iff_cdf hX₂ hX₁ hF₂ hF₁ A, hF_strict.le_iff_le,
      locationScale_zscore_le_iff_of_gt hσ₁ hσ A, hsw, Set.mem_Iic]

/-- Strict survival-probability comparison above the changepoint when `0 < σ₁ < σ₂` and `F` is
strictly increasing: `P₁(X₁ > A) < P₂(X₂ > A)` if and only if
`locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < A`. -/
theorem prob_gt_lt_iff_of_lt_of_strictMono {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF_strict : StrictMono F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (A : ℝ) :
    P₁.real {ω | A < X₁ ω} < P₂.real {ω | A < X₂ ω} ↔
      locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < A := by
  rw [prob_gt_lt_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A, hF_strict.lt_iff_lt,
    locationScale_zscore_lt_iff_of_lt hσ₁ hσ A]

/-- Strict survival-probability comparison below the changepoint when `0 < σ₂ < σ₁` and `F` is
strictly increasing: `P₁(X₁ > A) < P₂(X₂ > A)` if and only if
`A < locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem prob_gt_lt_iff_of_gt_of_strictMono {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    {F : ℝ → ℝ} (hF_strict : StrictMono F) {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (hF₁ : ∀ x, cdf (P₁.map X₁) x = F ((x - μ₁) / σ₁))
    (hF₂ : ∀ x, cdf (P₂.map X₂) x = F ((x - μ₂) / σ₂)) (A : ℝ) :
    P₁.real {ω | A < X₁ ω} < P₂.real {ω | A < X₂ ω} ↔
      A < locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ := by
  rw [prob_gt_lt_prob_gt_iff_cdf hX₁ hX₂ hF₁ hF₂ A, hF_strict.lt_iff_lt,
    locationScale_zscore_lt_iff_of_gt hσ₂ hσ A]

/-- `HasLaw` affine-pushforward corollary for equal scales: if `Xᵢ` has law `μ₀.map (μᵢ + σᵢ ·)`
with `σ₁ = σ₂ > 0`, then `FirstOrderStochDom P₁ X₁ P₂ X₂ ↔ μ₁ ≤ μ₂`. -/
theorem lemma1_part1_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ = σ₂)
    (hX₁ : HasLaw X₁ (μ₀.map fun z ↦ μ₁ + σ₁ * z) P₁)
    (hX₂ : HasLaw X₂ (μ₀.map fun z ↦ μ₂ + σ₂ * z) P₂) :
    FirstOrderStochDom P₁ X₁ P₂ X₂ ↔ μ₁ ≤ μ₂ := by
  let _ : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure
  exact lemma1_part1 hX₁.aemeasurable hX₂.aemeasurable (isCdf_cdf μ₀) hσ₁ hσ
    (cdf_map_of_hasLaw_affine hσ₁ hX₁) (cdf_map_of_hasLaw_affine (hσ ▸ hσ₁) hX₂)

/-- `HasLaw` affine-pushforward corollary for `0 < σ₂ < σ₁`: `X₁` is interval-stochastically
dominated by `X₂` on `(-∞, A_cp]` and `X₂` is interval-stochastically dominated by `X₁` on
`(-∞, A_cp]ᶜ`, where `A_cp = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part2_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁)
    (hX₁ : HasLaw X₁ (μ₀.map fun z ↦ μ₁ + σ₁ * z) P₁)
    (hX₂ : HasLaw X₂ (μ₀.map fun z ↦ μ₂ + σ₂ * z) P₂) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Iic (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂))ᶜ := by
  let _ : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure
  exact lemma1_part2 hX₁.aemeasurable hX₂.aemeasurable (isCdf_cdf μ₀) hσ₂ hσ
    (cdf_map_of_hasLaw_affine (hσ₂.trans hσ) hX₁) (cdf_map_of_hasLaw_affine hσ₂ hX₂)

/-- `HasLaw` affine-pushforward corollary for `0 < σ₁ < σ₂`: `X₁` is interval-stochastically
dominated by `X₂` on `[A_cp, ∞)` and `X₂` is interval-stochastically dominated by `X₁` on
`[A_cp, ∞)ᶜ`, where `A_cp = locationScaleChangepoint μ₁ σ₁ μ₂ σ₂`. -/
theorem lemma1_part3_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hX₁ : HasLaw X₁ (μ₀.map fun z ↦ μ₁ + σ₁ * z) P₁)
    (hX₂ : HasLaw X₂ (μ₀.map fun z ↦ μ₂ + σ₂ * z) P₂) :
    IntervalStochDom P₁ X₁ P₂ X₂ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
      IntervalStochDom P₂ X₂ P₁ X₁ (Set.Ici (locationScaleChangepoint μ₁ σ₁ μ₂ σ₂))ᶜ := by
  let _ : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure
  exact lemma1_part3 hX₁.aemeasurable hX₂.aemeasurable (isCdf_cdf μ₀) hσ₁ hσ
    (cdf_map_of_hasLaw_affine hσ₁ hX₁) (cdf_map_of_hasLaw_affine (hσ₁.trans hσ) hX₂)

/-- `HasLaw` affine-pushforward corollary for equality of survival probabilities at the changepoint
`locationScaleChangepoint μ₁ σ₁ μ₂ σ₂` when `0 < σ₁`, `0 < σ₂`, and `σ₁ ≠ σ₂`. -/
theorem prob_gt_eq_at_changepoint_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hne : σ₁ ≠ σ₂)
    (hX₁ : HasLaw X₁ (μ₀.map fun z ↦ μ₁ + σ₁ * z) P₁)
    (hX₂ : HasLaw X₂ (μ₀.map fun z ↦ μ₂ + σ₂ * z) P₂) :
    P₂.real {ω | locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < X₂ ω} =
      P₁.real {ω | locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ < X₁ ω} := by
  let _ : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure
  exact prob_gt_eq_at_changepoint hX₁.aemeasurable hX₂.aemeasurable hσ₁ hσ₂ hne
    (cdf_map_of_hasLaw_affine hσ₁ hX₁) (cdf_map_of_hasLaw_affine hσ₂ hX₂)

end LocationScaleLemma

/-! ### Normal distribution example -/

section GaussianExample

private lemma cdf_gaussian_zero_one (x : ℝ) :
    cdf ((gaussianReal 0 1).map id) x = cdf (gaussianReal 0 1) ((x - 0) / 1) := by
  simp [Measure.map_id]

private lemma cdf_gaussian_one_one (x : ℝ) :
    cdf ((gaussianReal 1 1).map id) x = cdf (gaussianReal 0 1) ((x - 1) / 1) := by
  rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero x]
  norm_num

private lemma cdf_gaussian_one_four (x : ℝ) :
    cdf ((gaussianReal 1 (2 ^ 2)).map id) x = cdf (gaussianReal 0 1) ((x - 1) / 2) := by
  have hv : ((2 ^ 2 : ℝ≥0) ≠ 0) := by norm_num
  rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 hv x]
  have hsqrt : √(((2 ^ 2 : ℝ≥0) : ℝ)) = 2 := by
    push_cast
    exact Real.sqrt_sq (by norm_num)
  rw [hsqrt]

/-- In the normal-distribution example `μ_C = 1`, `σ_C = 1`, `μ_T = 1`, `σ_T = 2`, the
location-scale changepoint equals `1`. -/
theorem example_changepoint_eq_one :
    locationScaleChangepoint 1 1 1 2 = 1 := by
  rw [locationScaleChangepoint_apply]
  norm_num

/-- In the normal-distribution example `X_C ∼ N(1, 1)` and `X_T ∼ N(1, 2²)`, `X_C` is
interval-stochastically dominated by `X_T` on `[1, ∞)` and `X_T` is interval-stochastically
dominated by `X_C` on both `[1, ∞)ᶜ = (-∞, 1)` and `(-∞, 1]`. -/
theorem example_gaussian_intervalStochDom :
    IntervalStochDom (gaussianReal 1 1) id (gaussianReal 1 (2 ^ 2)) id (Set.Ici 1) ∧
      IntervalStochDom (gaussianReal 1 (2 ^ 2)) id (gaussianReal 1 1) id (Set.Ici 1)ᶜ ∧
      IntervalStochDom (gaussianReal 1 (2 ^ 2)) id (gaussianReal 1 1) id (Set.Iic 1) := by
  have hmain := lemma1_part3_Ici_and_Iic
    (P₁ := gaussianReal 1 1) (P₂ := gaussianReal 1 (2 ^ 2))
    aemeasurable_id aemeasurable_id (isCdf_cdf (gaussianReal 0 1))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    cdf_gaussian_one_one cdf_gaussian_one_four
  rw [example_changepoint_eq_one] at hmain
  refine ⟨hmain.1, hmain.2.mono ?_, hmain.2⟩
  rw [Set.compl_Ici]
  exact Set.Iio_subset_Iic_self

/-- At `A = 2` (above the changepoint `1`), `N(1, 2²)` puts strictly greater mass on `(2, ∞)` than
`N(1, 1)`. -/
theorem example_gaussian_strict_at_two :
    (gaussianReal 1 1).real {x | 2 < x} < (gaussianReal 1 (2 ^ 2)).real {x | 2 < x} := by
  have hlt := (prob_gt_lt_iff_of_lt_of_strictMono
    (P₁ := gaussianReal 1 1) (P₂ := gaussianReal 1 (2 ^ 2))
    aemeasurable_id aemeasurable_id
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    cdf_gaussian_one_one cdf_gaussian_one_four 2).mpr
    (by rw [example_changepoint_eq_one]; norm_num)
  simpa only [id_eq] using hlt

/-- At `A = 0` (below the changepoint `1`), the ordering reverses strictly: `N(1, 1)` puts
strictly greater mass on `(0, ∞)` than `N(1, 2²)`. -/
theorem example_gaussian_strict_reversal_at_zero :
    (gaussianReal 1 (2 ^ 2)).real {x | 0 < x} < (gaussianReal 1 1).real {x | 0 < x} := by
  have hlt := (prob_gt_lt_iff_of_gt_of_strictMono
    (P₁ := gaussianReal 1 (2 ^ 2)) (P₂ := gaussianReal 1 1)
    aemeasurable_id aemeasurable_id
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    cdf_gaussian_one_four cdf_gaussian_one_one 0).mpr
    (by rw [locationScaleChangepoint_swap (by norm_num) (by norm_num) (by norm_num),
      example_changepoint_eq_one]; norm_num)
  simpa only [id_eq] using hlt

/-- At the changepoint `A = 1`, `N(1, 2²)` and `N(1, 1)` assign equal probability to `(1, ∞)`. -/
theorem example_gaussian_eq_at_one :
    (gaussianReal 1 (2 ^ 2)).real {x | 1 < x} = (gaussianReal 1 1).real {x | 1 < x} := by
  have heq := prob_gt_eq_at_changepoint
    (P₁ := gaussianReal 1 1) (P₂ := gaussianReal 1 (2 ^ 2))
    aemeasurable_id aemeasurable_id
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) ≠ 2)
    cdf_gaussian_one_one cdf_gaussian_one_four
  rw [example_changepoint_eq_one] at heq
  simpa only [id_eq] using heq

/-- Even though `standardizedMeanDiff 1 1 1 = 0`, neither `N(1, 1)` nor `N(1, 2²)` first-order
stochastically dominates the other globally. -/
theorem example_gaussian_not_firstOrderStochDom :
    standardizedMeanDiff 1 1 1 = 0 ∧
      ¬ FirstOrderStochDom (gaussianReal 1 1) id (gaussianReal 1 (2 ^ 2)) id ∧
      ¬ FirstOrderStochDom (gaussianReal 1 (2 ^ 2)) id (gaussianReal 1 1) id := by
  refine ⟨standardizedMeanDiff_self 1 1, ?_, ?_⟩
  · intro h
    exact example_gaussian_strict_reversal_at_zero.not_ge (h 0)
  · intro h
    exact example_gaussian_strict_at_two.not_ge (h 2)

/-- Non-vacuity witness for equal-scale first-order stochastic dominance: `N(0, 1) ≼ N(1, 1)`
holds globally, whereas the reverse dominance `N(1, 1) ≼ N(0, 1)` fails. -/
theorem example_gaussian_equal_scale_stochDom :
    FirstOrderStochDom (gaussianReal 0 1) id (gaussianReal 1 1) id ∧
      ¬ FirstOrderStochDom (gaussianReal 1 1) id (gaussianReal 0 1) id := by
  constructor
  · exact (lemma1_part1 (P₁ := gaussianReal 0 1) (P₂ := gaussianReal 1 1)
      aemeasurable_id aemeasurable_id (isCdf_cdf (gaussianReal 0 1))
      (by norm_num : (0 : ℝ) < 1) rfl cdf_gaussian_zero_one cdf_gaussian_one_one).mpr
      (by norm_num)
  · intro h
    have hle := (lemma1_part1 (P₁ := gaussianReal 1 1) (P₂ := gaussianReal 0 1)
      aemeasurable_id aemeasurable_id (isCdf_cdf (gaussianReal 0 1))
      (by norm_num : (0 : ℝ) < 1) rfl cdf_gaussian_one_one cdf_gaussian_zero_one).mp h
    linarith

/-- Non-vacuity witness for unequal-scale interval stochastic dominance with `σ₂ < σ₁`:
`N(1, 2²)` is interval-stochastically dominated by `N(1, 1)` on `(-∞, 1]`, and `N(1, 1)` is
interval-stochastically dominated by `N(1, 2²)` on `(-∞, 1]ᶜ`. -/
theorem example_gaussian_gt_scale_intervalStochDom :
    IntervalStochDom (gaussianReal 1 (2 ^ 2)) id (gaussianReal 1 1) id (Set.Iic 1) ∧
      IntervalStochDom (gaussianReal 1 1) id (gaussianReal 1 (2 ^ 2)) id (Set.Iic 1)ᶜ := by
  have hmain := lemma1_part2
    (P₁ := gaussianReal 1 (2 ^ 2)) (P₂ := gaussianReal 1 1)
    aemeasurable_id aemeasurable_id (isCdf_cdf (gaussianReal 0 1))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    cdf_gaussian_one_four cdf_gaussian_one_one
  rwa [locationScaleChangepoint_eq_self_of_mean_eq] at hmain

end GaussianExample

end Papers.arxiv_2512_08823
