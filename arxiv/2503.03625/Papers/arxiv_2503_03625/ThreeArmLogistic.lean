module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Georgiou, Daniel Jungen, Luise
   Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos,
   "Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To
   Do or Not To Do?", arXiv:2503.03625, https://arxiv.org/abs/2503.03625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2503_03625.ConditionalLogistic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid

/-!
# Three-Arm Conditional Logistic Law, Directional Monotonicity, and Score Root Uniqueness

This module develops the three-arm conditional logistic regression theory
(`sec:likelihood_of_success` and Appendix S6 `sec:stats_proof`, Result 1) for three-arm comparisons
(`MAiNGO`, `ILS`, `IMS`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_03625.threeArmBinomJointProb`,
  `Papers.arxiv_2503_03625.cond_threeArmBinomJointProb_eq_noncentral`,
  `Papers.arxiv_2503_03625.cond_threeArmBinomJointProb_zero`,
  `Papers.arxiv_2503_03625.threeArmCondMean1_eq_conditional_expectation`,
  `Papers.arxiv_2503_03625.threeArmCondMean2_eq_conditional_expectation`: three-arm
  nuisance-parameter elimination under `SatisfiesThreeArmOddsRatio` yielding the trivariate
  noncentral hypergeometric conditional law and linking `threeArmCondMean1`/`threeArmCondMean2`
  to conditional expectations.
- `Papers.arxiv_2503_03625.threeArmCondZ_pos`,
  `Papers.arxiv_2503_03625.threeArmCondMean1_nonneg`,
  `Papers.arxiv_2503_03625.threeArmCondMean2_nonneg`,
  `Papers.arxiv_2503_03625.threeArmCondMean1_le`,
  `Papers.arxiv_2503_03625.threeArmCondMean2_le`,
  `Papers.arxiv_2503_03625.continuous_threeArmCondZ`,
  `Papers.arxiv_2503_03625.continuous_threeArmCondMean1`,
  `Papers.arxiv_2503_03625.continuous_threeArmCondMean2`,
  `Papers.arxiv_2503_03625.norm_threeArmCondScore_le`,
  `Papers.arxiv_2503_03625.threeArmCondMean_directional_strict`,
  `Papers.arxiv_2503_03625.threeArmCondScore_directional_strict_anti`: positivity of the
  partition sum on `T ≤ n₀ + n₁ + n₂`, uniform `[0, n_k]` mean bounds, continuity, score norm
  bounds, and strict directional anti-monotonicity on informative totals `0 < T < n₀ + n₁ + n₂`.
- `Papers.arxiv_2503_03625.popThreeArmCondScore`,
  `Papers.arxiv_2503_03625.integrable_threeArmCondScore`,
  `Papers.arxiv_2503_03625.continuous_popThreeArmCondScore`,
  `Papers.arxiv_2503_03625.popThreeArmCondScore_directional_strict_anti`,
  `Papers.arxiv_2503_03625.popThreeArmCondScore_eq_zero_iff`,
  `Papers.arxiv_2503_03625.hasIdentifiableZero_popThreeArmCondScore_box`: population score root
  uniqueness at `(0, 0)` and compact-box identifiability.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_03625

/-! ### 1. Three-Arm Binomial Joint Mass and Nuisance Elimination -/

/-- Independent three-arm binomial joint probability of observing `(T - (k₁ + k₂), k₁, k₂)`
successes in `(n₀, n₁, n₂)` Bernoulli trials with success probabilities `(p₀, p₁, p₂)`. -/
noncomputable def threeArmBinomJointProb (n₀ n₁ n₂ : ℕ) (p₀ p₁ p₂ : ℝ)
    (k₁ k₂ T : ℕ) : ℝ :=
  if k₁ ≤ n₁ ∧ k₂ ≤ n₂ ∧ k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
    ((n₀.choose (T - (k₁ + k₂)) : ℝ) * p₀ ^ (T - (k₁ + k₂)) *
        (1 - p₀) ^ (n₀ - (T - (k₁ + k₂)))) *
      ((n₁.choose k₁ : ℝ) * p₁ ^ k₁ * (1 - p₁) ^ (n₁ - k₁)) *
      ((n₂.choose k₂ : ℝ) * p₂ ^ k₂ * (1 - p₂) ^ (n₂ - k₂))
  else 0

/-- Unfolding lemma for `threeArmBinomJointProb`. -/
lemma threeArmBinomJointProb_def (n₀ n₁ n₂ : ℕ) (p₀ p₁ p₂ : ℝ) (k₁ k₂ T : ℕ) :
    threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T =
      if k₁ ≤ n₁ ∧ k₂ ≤ n₂ ∧ k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
        ((n₀.choose (T - (k₁ + k₂)) : ℝ) * p₀ ^ (T - (k₁ + k₂)) *
            (1 - p₀) ^ (n₀ - (T - (k₁ + k₂)))) *
          ((n₁.choose k₁ : ℝ) * p₁ ^ k₁ * (1 - p₁) ^ (n₁ - k₁)) *
          ((n₂.choose k₂ : ℝ) * p₂ ^ k₂ * (1 - p₂) ^ (n₂ - k₂))
      else 0 := by
  rfl

/-- Evaluation of `threeArmBinomJointProb` on its valid count domain. -/
lemma threeArmBinomJointProb_of_mem {n₀ n₁ n₂ k₁ k₂ T : ℕ} (p₀ p₁ p₂ : ℝ)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hkT : k₁ + k₂ ≤ T) (hT0 : T - (k₁ + k₂) ≤ n₀) :
    threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T =
      ((n₀.choose (T - (k₁ + k₂)) : ℝ) * p₀ ^ (T - (k₁ + k₂)) *
          (1 - p₀) ^ (n₀ - (T - (k₁ + k₂)))) *
        ((n₁.choose k₁ : ℝ) * p₁ ^ k₁ * (1 - p₁) ^ (n₁ - k₁)) *
        ((n₂.choose k₂ : ℝ) * p₂ ^ k₂ * (1 - p₂) ^ (n₂ - k₂)) := by
  simp [threeArmBinomJointProb_def, hk₁, hk₂, hkT, hT0]

private lemma pow_mul_one_sub_pow_eq_odds' {p : ℝ} (hp1 : p < 1) {j n : ℕ} (hjn : j ≤ n) :
    p ^ j * (1 - p) ^ (n - j) = (odds p) ^ j * (1 - p) ^ n := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [odds_def, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero j h1p), mul_assoc,
    ← pow_add, Nat.sub_add_cancel hjn]

private lemma threeArmBinomJointProb_factor {n₀ n₁ n₂ k₁ k₂ T : ℕ} {p₀ p₁ p₂ α β : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁1 : p₁ < 1) (hp₂1 : p₂ < 1)
    (hOR : SatisfiesThreeArmOddsRatio p₁ p₂ p₀ α β)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hkT : k₁ + k₂ ≤ T) (hT0 : T - (k₁ + k₂) ≤ n₀) :
    threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T =
      ((n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))) *
        ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (1 - p₂) ^ n₂ * (odds p₀) ^ T) := by
  rw [satisfiesThreeArmOddsRatio_iff] at hOR
  have hodds₀_ne : odds p₀ ≠ 0 := (odds_pos hp₀0 hp₀1).ne'
  have hp₁eq : odds p₁ = Real.exp α * odds p₀ := (div_eq_iff hodds₀_ne).mp hOR.1
  have hp₂eq : odds p₂ = Real.exp β * odds p₀ := (div_eq_iff hodds₀_ne).mp hOR.2
  rw [threeArmBinomJointProb_of_mem p₀ p₁ p₂ hk₁ hk₂ hkT hT0]
  calc
    ((n₀.choose (T - (k₁ + k₂)) : ℝ) * p₀ ^ (T - (k₁ + k₂)) *
          (1 - p₀) ^ (n₀ - (T - (k₁ + k₂)))) *
        ((n₁.choose k₁ : ℝ) * p₁ ^ k₁ * (1 - p₁) ^ (n₁ - k₁)) *
        ((n₂.choose k₂ : ℝ) * p₂ ^ k₂ * (1 - p₂) ^ (n₂ - k₂))
        = (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
            ((p₀ ^ (T - (k₁ + k₂)) * (1 - p₀) ^ (n₀ - (T - (k₁ + k₂)))) *
              (p₁ ^ k₁ * (1 - p₁) ^ (n₁ - k₁)) * (p₂ ^ k₂ * (1 - p₂) ^ (n₂ - k₂))) := by
          ring
    _ = (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          (((odds p₀) ^ (T - (k₁ + k₂)) * (1 - p₀) ^ n₀) *
            ((odds p₁) ^ k₁ * (1 - p₁) ^ n₁) * ((odds p₂) ^ k₂ * (1 - p₂) ^ n₂)) := by
          rw [pow_mul_one_sub_pow_eq_odds' hp₀1 hT0, pow_mul_one_sub_pow_eq_odds' hp₁1 hk₁,
            pow_mul_one_sub_pow_eq_odds' hp₂1 hk₂]
    _ = (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          ((Real.exp α) ^ k₁ * (Real.exp β) ^ k₂ *
            ((odds p₀) ^ (T - (k₁ + k₂)) * ((odds p₀) ^ k₁ * (odds p₀) ^ k₂)) *
            ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (1 - p₂) ^ n₂)) := by
          rw [hp₁eq, hp₂eq, mul_pow, mul_pow]
          ring
    _ = ((n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
            Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))) *
          ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (1 - p₂) ^ n₂ * (odds p₀) ^ T) := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hkT, Real.exp_add,
            ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          ring_nf

/-- **Three-arm nuisance-parameter elimination (Andersen 1970)**: under
`SatisfiesThreeArmOddsRatio p₁ p₂ p₀ α β`, the conditional probability of observing `(k₁, k₂)`
successes given total count `T` depends only on `(α, β)` and not on `(p₀, p₁, p₂)`. -/
theorem cond_threeArmBinomJointProb_eq_noncentral {n₀ n₁ n₂ k₁ k₂ T : ℕ} {p₀ p₁ p₂ α β : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁1 : p₁ < 1) (hp₂1 : p₂ < 1)
    (hOR : SatisfiesThreeArmOddsRatio p₁ p₂ p₀ α β)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hkT : k₁ + k₂ ≤ T) (hT0 : T - (k₁ + k₂) ≤ n₀) :
    threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T /
        (∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
          if j₁ + j₂ ≤ T ∧ T - (j₁ + j₂) ≤ n₀ then
            threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ j₁ j₂ T
          else 0) =
      ((n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))) /
        threeArmCondZ n₀ n₁ n₂ T α β := by
  let C : ℝ := (1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (1 - p₂) ^ n₂ * (odds p₀) ^ T
  have h1p₀ : 0 < 1 - p₀ := sub_pos.mpr hp₀1
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁1
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂1
  have hodds₀ : 0 < odds p₀ := odds_pos hp₀0 hp₀1
  have hC : C ≠ 0 := by positivity
  have hnum := threeArmBinomJointProb_factor hp₀0 hp₀1 hp₁1 hp₂1 hOR hk₁ hk₂ hkT hT0
  have hden :
      (∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
        if j₁ + j₂ ≤ T ∧ T - (j₁ + j₂) ≤ n₀ then
          threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ j₁ j₂ T
        else 0) = threeArmCondZ n₀ n₁ n₂ T α β * C := by
    rw [threeArmCondZ_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁le : j₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂le : j₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    split_ifs with hcond
    · exact threeArmBinomJointProb_factor hp₀0 hp₀1 hp₁1 hp₂1 hOR
        hj₁le hj₂le hcond.1 hcond.2
    · simp
  rw [hnum, hden, mul_div_mul_right _ _ hC]

/-- At `(α, β) = (0, 0)`, the conditional three-arm law reduces to the central trivariate
hypergeometric probability mass. -/
theorem cond_threeArmBinomJointProb_zero {n₀ n₁ n₂ k₁ k₂ T : ℕ} {p₀ p₁ p₂ : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁1 : p₁ < 1) (hp₂1 : p₂ < 1)
    (hOR : SatisfiesThreeArmOddsRatio p₁ p₂ p₀ 0 0)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hkT : k₁ + k₂ ≤ T) (hT0 : T - (k₁ + k₂) ≤ n₀) :
    threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T /
        (∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
          if j₁ + j₂ ≤ T ∧ T - (j₁ + j₂) ≤ n₀ then
            threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ j₁ j₂ T
          else 0) =
      ((n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ)) /
        ((n₀ + n₁ + n₂).choose T : ℝ) := by
  rw [cond_threeArmBinomJointProb_eq_noncentral hp₀0 hp₀1 hp₁1 hp₂1 hOR
      hk₁ hk₂ hkT hT0,
    threeArmCondZ_zero]
  simp

/-- Equivalence between `threeArmCondMean1` and the conditional expectation of arm 1 successes
given `T` under `threeArmBinomJointProb`. -/
theorem threeArmCondMean1_eq_conditional_expectation {n₀ n₁ n₂ T : ℕ} {p₀ p₁ p₂ α β : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁1 : p₁ < 1) (hp₂1 : p₂ < 1)
    (hOR : SatisfiesThreeArmOddsRatio p₁ p₂ p₀ α β) :
    threeArmCondMean1 n₀ n₁ n₂ T α β =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          (k₁ : ℝ) * (threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T /
            (∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
              if j₁ + j₂ ≤ T ∧ T - (j₁ + j₂) ≤ n₀ then
                threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ j₁ j₂ T
              else 0))
        else 0 := by
  rw [threeArmCondMean1_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hk₁le : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  have hk₂le : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  split_ifs with hcond
  · rw [cond_threeArmBinomJointProb_eq_noncentral hp₀0 hp₀1 hp₁1 hp₂1 hOR
        hk₁le hk₂le hcond.1 hcond.2]
    ring
  · simp

/-- Equivalence between `threeArmCondMean2` and the conditional expectation of arm 2 successes
given `T` under `threeArmBinomJointProb`. -/
theorem threeArmCondMean2_eq_conditional_expectation {n₀ n₁ n₂ T : ℕ} {p₀ p₁ p₂ α β : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hp₁1 : p₁ < 1) (hp₂1 : p₂ < 1)
    (hOR : SatisfiesThreeArmOddsRatio p₁ p₂ p₀ α β) :
    threeArmCondMean2 n₀ n₁ n₂ T α β =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          (k₂ : ℝ) * (threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ k₁ k₂ T /
            (∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
              if j₁ + j₂ ≤ T ∧ T - (j₁ + j₂) ≤ n₀ then
                threeArmBinomJointProb n₀ n₁ n₂ p₀ p₁ p₂ j₁ j₂ T
              else 0))
        else 0 := by
  rw [threeArmCondMean2_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hk₁le : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  have hk₂le : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  split_ifs with hcond
  · rw [cond_threeArmBinomJointProb_eq_noncentral hp₀0 hp₀1 hp₁1 hp₂1 hOR
        hk₁le hk₂le hcond.1 hcond.2]
    ring
  · simp

/-! ### 2. Positivity, Boundedness, Continuity, and Directional Strict Monotonicity -/

private noncomputable def armWeight (n₀ n₁ n₂ T : ℕ) (α β : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  if k₁ ≤ n₁ ∧ k₂ ≤ n₂ ∧ k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
    (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
      Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
  else 0

private lemma armWeight_nonneg (n₀ n₁ n₂ T : ℕ) (α β : ℝ) (k₁ k₂ : ℕ) :
    0 ≤ armWeight n₀ n₁ n₂ T α β k₁ k₂ := by
  dsimp only [armWeight]
  split_ifs <;> positivity

private lemma armWeight_pos {n₀ n₁ n₂ T k₁ k₂ : ℕ} (α β : ℝ)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hkT : k₁ + k₂ ≤ T) (hT0 : T - (k₁ + k₂) ≤ n₀) :
    0 < armWeight n₀ n₁ n₂ T α β k₁ k₂ := by
  dsimp only [armWeight]
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hk₁, hk₂, hkT, hT0⟩)]
  have hc₀ : (0 : ℝ) < (n₀.choose (T - (k₁ + k₂)) : ℝ) := by exact_mod_cast Nat.choose_pos hT0
  have hc₁ : (0 : ℝ) < (n₁.choose k₁ : ℝ) := by exact_mod_cast Nat.choose_pos hk₁
  have hc₂ : (0 : ℝ) < (n₂.choose k₂ : ℝ) := by exact_mod_cast Nat.choose_pos hk₂
  positivity

private lemma sum_mul_armWeight_eq (n₀ n₁ n₂ T : ℕ) (α β : ℝ) (c : ℕ → ℕ → ℝ) :
    (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
      if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
        c k₁ k₂ * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
      else 0) =
    ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
      c k₁ k₂ * armWeight n₀ n₁ n₂ T α β k₁ k₂ := by
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  have hk₁le : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have hk₂le : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  dsimp only [armWeight]
  simp only [hk₁le, hk₂le, true_and]
  split_ifs <;> ring

private lemma threeArmCondZ_eq_sum_armWeight (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondZ n₀ n₁ n₂ T α β =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        armWeight n₀ n₁ n₂ T α β k₁ k₂ := by
  rw [threeArmCondZ_def]
  simpa using sum_mul_armWeight_eq n₀ n₁ n₂ T α β (fun _ _ ↦ 1)

private lemma threeArmCondMean1_eq_sum_armWeight (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean1 n₀ n₁ n₂ T α β =
      (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        (k₁ : ℝ) * armWeight n₀ n₁ n₂ T α β k₁ k₂) / threeArmCondZ n₀ n₁ n₂ T α β := by
  rw [threeArmCondMean1_def, sum_mul_armWeight_eq n₀ n₁ n₂ T α β (fun k₁ _ ↦ (k₁ : ℝ))]

private lemma threeArmCondMean2_eq_sum_armWeight (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean2 n₀ n₁ n₂ T α β =
      (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        (k₂ : ℝ) * armWeight n₀ n₁ n₂ T α β k₁ k₂) / threeArmCondZ n₀ n₁ n₂ T α β := by
  rw [threeArmCondMean2_def, sum_mul_armWeight_eq n₀ n₁ n₂ T α β (fun _ k₂ ↦ (k₂ : ℝ))]

/-- Strict positivity of the normalizing constant `threeArmCondZ n₀ n₁ n₂ T α β` whenever
`T ≤ n₀ + n₁ + n₂`. -/
theorem threeArmCondZ_pos {n₀ n₁ n₂ T : ℕ} (hT : T ≤ n₀ + n₁ + n₂) (α β : ℝ) :
    0 < threeArmCondZ n₀ n₁ n₂ T α β := by
  rw [threeArmCondZ_eq_sum_armWeight]
  let k₁ : ℕ := min T n₁
  let k₂ : ℕ := min (T - k₁) n₂
  have hk₁ : k₁ ≤ n₁ := min_le_right _ _
  have hk₂ : k₂ ≤ n₂ := min_le_right _ _
  have hkT : k₁ + k₂ ≤ T := by omega
  have hT0 : T - (k₁ + k₂) ≤ n₀ := by omega
  have hmem₁ : k₁ ∈ Finset.range (n₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)
  have hmem₂ : k₂ ∈ Finset.range (n₂ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk₂)
  have hterm : armWeight n₀ n₁ n₂ T α β k₁ k₂ ≤
      ∑ j₂ ∈ Finset.range (n₂ + 1), armWeight n₀ n₁ n₂ T α β k₁ j₂ :=
    Finset.single_le_sum (fun j₂ _ ↦ armWeight_nonneg n₀ n₁ n₂ T α β k₁ j₂) hmem₂
  have houter :
      (∑ j₂ ∈ Finset.range (n₂ + 1), armWeight n₀ n₁ n₂ T α β k₁ j₂) ≤
        ∑ j₁ ∈ Finset.range (n₁ + 1), ∑ j₂ ∈ Finset.range (n₂ + 1),
          armWeight n₀ n₁ n₂ T α β j₁ j₂ :=
    Finset.single_le_sum
      (fun j₁ _ ↦ Finset.sum_nonneg fun j₂ _ ↦ armWeight_nonneg n₀ n₁ n₂ T α β j₁ j₂) hmem₁
  exact (armWeight_pos α β hk₁ hk₂ hkT hT0).trans_le (hterm.trans houter)

/-- Nonnegativity of `threeArmCondMean1`. -/
theorem threeArmCondMean1_nonneg (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    0 ≤ threeArmCondMean1 n₀ n₁ n₂ T α β := by
  rw [threeArmCondMean1_eq_sum_armWeight, threeArmCondZ_eq_sum_armWeight]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (armWeight_nonneg _ _ _ _ _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ armWeight_nonneg _ _ _ _ _ _ _ _)

/-- Nonnegativity of `threeArmCondMean2`. -/
theorem threeArmCondMean2_nonneg (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    0 ≤ threeArmCondMean2 n₀ n₁ n₂ T α β := by
  rw [threeArmCondMean2_eq_sum_armWeight, threeArmCondZ_eq_sum_armWeight]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (armWeight_nonneg _ _ _ _ _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ armWeight_nonneg _ _ _ _ _ _ _ _)

/-- Upper bound `threeArmCondMean1 n₀ n₁ n₂ T α β ≤ n₁` for all `(α, β)`. -/
theorem threeArmCondMean1_le (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean1 n₀ n₁ n₂ T α β ≤ (n₁ : ℝ) := by
  rw [threeArmCondMean1_eq_sum_armWeight]
  by_cases hZ : threeArmCondZ n₀ n₁ n₂ T α β = 0
  · rw [hZ, div_zero]
    exact Nat.cast_nonneg _
  · have hZpos : 0 < threeArmCondZ n₀ n₁ n₂ T α β := by
      rw [threeArmCondZ_eq_sum_armWeight]
      exact lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ armWeight_nonneg _ _ _ _ _ _ _ _)
        (fun h ↦ hZ (threeArmCondZ_eq_sum_armWeight n₀ n₁ n₂ T α β ▸ h.symm))
    rw [div_le_iff₀ hZpos, threeArmCondZ_eq_sum_armWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
    have hk₁le : (k₁ : ℝ) ≤ (n₁ : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right hk₁le (armWeight_nonneg _ _ _ _ _ _ _ _)

/-- Upper bound `threeArmCondMean2 n₀ n₁ n₂ T α β ≤ n₂` for all `(α, β)`. -/
theorem threeArmCondMean2_le (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean2 n₀ n₁ n₂ T α β ≤ (n₂ : ℝ) := by
  rw [threeArmCondMean2_eq_sum_armWeight]
  by_cases hZ : threeArmCondZ n₀ n₁ n₂ T α β = 0
  · rw [hZ, div_zero]
    exact Nat.cast_nonneg _
  · have hZpos : 0 < threeArmCondZ n₀ n₁ n₂ T α β := by
      rw [threeArmCondZ_eq_sum_armWeight]
      exact lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ armWeight_nonneg _ _ _ _ _ _ _ _)
        (fun h ↦ hZ (threeArmCondZ_eq_sum_armWeight n₀ n₁ n₂ T α β ▸ h.symm))
    rw [div_le_iff₀ hZpos, threeArmCondZ_eq_sum_armWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
    have hk₂le : (k₂ : ℝ) ≤ (n₂ : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
    exact mul_le_mul_of_nonneg_right hk₂le (armWeight_nonneg _ _ _ _ _ _ _ _)

/-- Joint continuity of `(α, β) ↦ threeArmCondZ n₀ n₁ n₂ T α β`. -/
theorem continuous_threeArmCondZ (n₀ n₁ n₂ T : ℕ) :
    Continuous (fun θ : ℝ × ℝ ↦ threeArmCondZ n₀ n₁ n₂ T θ.1 θ.2) := by
  simp_rw [threeArmCondZ_def]
  refine continuous_finsetSum _ fun k₁ _ ↦ continuous_finsetSum _ fun k₂ _ ↦ ?_
  split_ifs
  · exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
  · exact continuous_const

/-- Joint continuity of `(α, β) ↦ threeArmCondMean1 n₀ n₁ n₂ T α β` on `T ≤ n₀ + n₁ + n₂`. -/
theorem continuous_threeArmCondMean1 {n₀ n₁ n₂ T : ℕ} (hT : T ≤ n₀ + n₁ + n₂) :
    Continuous (fun θ : ℝ × ℝ ↦ threeArmCondMean1 n₀ n₁ n₂ T θ.1 θ.2) := by
  simp_rw [threeArmCondMean1_def]
  refine Continuous.div ?_ (continuous_threeArmCondZ n₀ n₁ n₂ T)
    fun θ ↦ (threeArmCondZ_pos hT θ.1 θ.2).ne'
  refine continuous_finsetSum _ fun k₁ _ ↦ continuous_finsetSum _ fun k₂ _ ↦ ?_
  split_ifs
  · exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
  · exact continuous_const

/-- Joint continuity of `(α, β) ↦ threeArmCondMean2 n₀ n₁ n₂ T α β` on `T ≤ n₀ + n₁ + n₂`. -/
theorem continuous_threeArmCondMean2 {n₀ n₁ n₂ T : ℕ} (hT : T ≤ n₀ + n₁ + n₂) :
    Continuous (fun θ : ℝ × ℝ ↦ threeArmCondMean2 n₀ n₁ n₂ T θ.1 θ.2) := by
  simp_rw [threeArmCondMean2_def]
  refine Continuous.div ?_ (continuous_threeArmCondZ n₀ n₁ n₂ T)
    fun θ ↦ (threeArmCondZ_pos hT θ.1 θ.2).ne'
  refine continuous_finsetSum _ fun k₁ _ ↦ continuous_finsetSum _ fun k₂ _ ↦ ?_
  split_ifs
  · exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
  · exact continuous_const

/-- Uniform norm bound on `threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ T` for arbitrary counts
`(y₁, y₂, T)`. -/
theorem norm_threeArmCondScore_le (n₀ n₁ n₂ : ℕ) (α β : ℝ) (y₁ y₂ T : ℕ) :
    ‖threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ T‖ ≤
      ((y₁ : ℝ) + (n₁ : ℝ)) + ((y₂ : ℝ) + (n₂ : ℝ)) := by
  have hy₁ : (0 : ℝ) ≤ (y₁ : ℝ) := Nat.cast_nonneg _
  have hy₂ : (0 : ℝ) ≤ (y₂ : ℝ) := Nat.cast_nonneg _
  have hn₁ : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ (n₂ : ℝ) := Nat.cast_nonneg _
  by_cases h : 0 < T ∧ T < n₀ + n₁ + n₂
  · rw [threeArmCondScore_of_mem h.1 h.2 α β, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hm1_0 := threeArmCondMean1_nonneg n₀ n₁ n₂ T α β
    have hm1_1 := threeArmCondMean1_le n₀ n₁ n₂ T α β
    have hm2_0 := threeArmCondMean2_nonneg n₀ n₁ n₂ T α β
    have hm2_1 := threeArmCondMean2_le n₀ n₁ n₂ T α β
    have h1 : |(y₁ : ℝ) - threeArmCondMean1 n₀ n₁ n₂ T α β| ≤ (y₁ : ℝ) + (n₁ : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |(y₂ : ℝ) - threeArmCondMean2 n₀ n₁ n₂ T α β| ≤ (y₂ : ℝ) + (n₂ : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    exact max_le (le_add_of_le_of_nonneg h1 (by positivity))
      (le_add_of_nonneg_of_le (by positivity) h2)
  · rw [threeArmCondScore_of_not_mem h α β]
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_self]
    positivity

private lemma armWeight_shift (n₀ n₁ n₂ T : ℕ) (α₁ β₁ α₂ β₂ : ℝ) (k₁ k₂ : ℕ) :
    armWeight n₀ n₁ n₂ T α₁ β₁ k₁ k₂ =
      armWeight n₀ n₁ n₂ T α₂ β₂ k₁ k₂ *
        Real.exp ((α₁ - α₂) * (k₁ : ℝ) + (β₁ - β₂) * (k₂ : ℝ)) := by
  dsimp only [armWeight]
  split_ifs
  · have hexp : α₁ * (k₁ : ℝ) + β₁ * (k₂ : ℝ) =
        (α₂ * (k₁ : ℝ) + β₂ * (k₂ : ℝ)) + ((α₁ - α₂) * (k₁ : ℝ) + (β₁ - β₂) * (k₂ : ℝ)) := by
      ring
    rw [hexp, Real.exp_add]
    ring
  · simp

private lemma double_sum_logsumexp_identity {ι : Type*} (s : Finset ι) (w d : ι → ℝ) :
    2 * ((∑ p ∈ s, w p * Real.exp (d p) * d p) * (∑ q ∈ s, w q) -
        (∑ p ∈ s, w p * d p) * (∑ q ∈ s, w q * Real.exp (d q))) =
      ∑ p ∈ s, ∑ q ∈ s, w p * w q * (d p - d q) * (Real.exp (d p) - Real.exp (d q)) := by
  calc
    2 * ((∑ p ∈ s, w p * Real.exp (d p) * d p) * (∑ q ∈ s, w q) -
        (∑ p ∈ s, w p * d p) * (∑ q ∈ s, w q * Real.exp (d q)))
        = 2 * ((∑ p ∈ s, ∑ q ∈ s, w p * w q * d p * Real.exp (d p)) -
            (∑ p ∈ s, ∑ q ∈ s, w p * w q * d p * Real.exp (d q))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
          · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p ∈ s, ∑ q ∈ s, (w p * w q * d p * Real.exp (d p) - w p * w q * d p * Real.exp (d q)) +
          ∑ p ∈ s, ∑ q ∈ s,
            (w q * w p * d q * Real.exp (d q) - w q * w p * d q * Real.exp (d p)) := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← Finset.sum_sub_distrib]
          conv_rhs => rhs; rw [Finset.sum_comm]
          ring
    _ = ∑ p ∈ s, ∑ q ∈ s, w p * w q * (d p - d q) * (Real.exp (d p) - Real.exp (d q)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- **Directional strict monotonicity of three-arm conditional expectations**: whenever
`0 < n₀`, `0 < n₁`, `0 < n₂`, `0 < T < n₀ + n₁ + n₂`, and `(α₁, β₁) ≠ (α₂, β₂)`,
the parameter difference `(α₁ - α₂, β₁ - β₂)` pairs strictly positively with the change in
conditional mean vector `(μ₁(α₁, β₁) - μ₁(α₂, β₂), μ₂(α₁, β₁) - μ₂(α₂, β₂))`. -/
theorem threeArmCondMean_directional_strict {n₀ n₁ n₂ T : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hT0 : 0 < T) (hTN : T < n₀ + n₁ + n₂)
    {α₁ β₁ α₂ β₂ : ℝ} (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    0 < (α₁ - α₂) * (threeArmCondMean1 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean1 n₀ n₁ n₂ T α₂ β₂) +
      (β₁ - β₂) * (threeArmCondMean2 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean2 n₀ n₁ n₂ T α₂ β₂) := by
  let S : Finset (ℕ × ℕ) := Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)
  let w : ℕ × ℕ → ℝ := fun p ↦ armWeight n₀ n₁ n₂ T α₂ β₂ p.1 p.2
  let d : ℕ × ℕ → ℝ := fun p ↦ (α₁ - α₂) * (p.1 : ℝ) + (β₁ - β₂) * (p.2 : ℝ)
  have hw_nn (p : ℕ × ℕ) : 0 ≤ w p := armWeight_nonneg _ _ _ _ _ _ _ _
  have hZ₁_pos : 0 < threeArmCondZ n₀ n₁ n₂ T α₁ β₁ := threeArmCondZ_pos hTN.le α₁ β₁
  have hZ₂_pos : 0 < threeArmCondZ n₀ n₁ n₂ T α₂ β₂ := threeArmCondZ_pos hTN.le α₂ β₂
  have hZ₂_eq : threeArmCondZ n₀ n₁ n₂ T α₂ β₂ = ∑ p ∈ S, w p := by
    rw [threeArmCondZ_eq_sum_armWeight, ← Finset.sum_product']
  have hZ₁_eq : threeArmCondZ n₀ n₁ n₂ T α₁ β₁ = ∑ p ∈ S, w p * Real.exp (d p) := by
    rw [threeArmCondZ_eq_sum_armWeight, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ armWeight_shift n₀ n₁ n₂ T α₁ β₁ α₂ β₂ p.1 p.2
  have hnum₁ :
      (α₁ - α₂) * threeArmCondMean1 n₀ n₁ n₂ T α₁ β₁ +
          (β₁ - β₂) * threeArmCondMean2 n₀ n₁ n₂ T α₁ β₁ =
        (∑ p ∈ S, w p * Real.exp (d p) * d p) / threeArmCondZ n₀ n₁ n₂ T α₁ β₁ := by
    rw [threeArmCondMean1_eq_sum_armWeight, threeArmCondMean2_eq_sum_armWeight,
      mul_div_assoc', mul_div_assoc', ← add_div, ← Finset.sum_product', ← Finset.sum_product']
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [armWeight_shift n₀ n₁ n₂ T α₁ β₁ α₂ β₂ p.1 p.2]
    dsimp only [w, d]
    ring
  have hnum₂ :
      (α₁ - α₂) * threeArmCondMean1 n₀ n₁ n₂ T α₂ β₂ +
          (β₁ - β₂) * threeArmCondMean2 n₀ n₁ n₂ T α₂ β₂ =
        (∑ p ∈ S, w p * d p) / threeArmCondZ n₀ n₁ n₂ T α₂ β₂ := by
    rw [threeArmCondMean1_eq_sum_armWeight, threeArmCondMean2_eq_sum_armWeight,
      mul_div_assoc', mul_div_assoc', ← add_div, ← Finset.sum_product', ← Finset.sum_product']
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [w, d]
    ring
  have hpair : ∃ p ∈ S, ∃ q ∈ S,
      0 < w p * w q * (d p - d q) * (Real.exp (d p) - Real.exp (d q)) := by
    by_cases hα : α₁ - α₂ ≠ 0
    · let s : ℕ := min (T - 1) ((n₁ - 1) + n₂)
      let k₁ : ℕ := min s (n₁ - 1)
      let k₂ : ℕ := s - k₁
      have hp_mem : (k₁, k₂) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hq_mem : (k₁ + 1, k₂) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hwp : 0 < w (k₁, k₂) :=
        armWeight_pos α₂ β₂ (by omega) (by omega) (by omega) (by omega)
      have hwq : 0 < w (k₁ + 1, k₂) :=
        armWeight_pos α₂ β₂ (by omega) (by omega) (by omega) (by omega)
      have hd_ne : d (k₁, k₂) ≠ d (k₁ + 1, k₂) := by
        dsimp only [d]
        push_cast
        intro heq
        apply hα
        linarith
      have hmono : 0 < (d (k₁, k₂) - d (k₁ + 1, k₂)) *
          (Real.exp (d (k₁, k₂)) - Real.exp (d (k₁ + 1, k₂))) := by
        rcases lt_or_gt_of_ne hd_ne with hlt | hgt
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.exp_lt_exp.mpr hlt))
        · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.exp_lt_exp.mpr hgt))
      refine ⟨(k₁, k₂), hp_mem, (k₁ + 1, k₂), hq_mem, ?_⟩
      simpa only [mul_assoc] using mul_pos (mul_pos hwp hwq) hmono
    · have hβ : β₁ - β₂ ≠ 0 := by
        push Not at hα
        intro h
        apply hne
        exact Prod.ext (sub_eq_zero.mp hα) (sub_eq_zero.mp h)
      let s : ℕ := min (T - 1) (n₁ + (n₂ - 1))
      let j₂ : ℕ := min s (n₂ - 1)
      let j₁ : ℕ := s - j₂
      have hp_mem : (j₁, j₂) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hq_mem : (j₁, j₂ + 1) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hwp : 0 < w (j₁, j₂) :=
        armWeight_pos α₂ β₂ (by omega) (by omega) (by omega) (by omega)
      have hwq : 0 < w (j₁, j₂ + 1) :=
        armWeight_pos α₂ β₂ (by omega) (by omega) (by omega) (by omega)
      have hd_ne : d (j₁, j₂) ≠ d (j₁, j₂ + 1) := by
        dsimp only [d]
        push_cast
        intro heq
        apply hβ
        linarith
      have hmono : 0 < (d (j₁, j₂) - d (j₁, j₂ + 1)) *
          (Real.exp (d (j₁, j₂)) - Real.exp (d (j₁, j₂ + 1))) := by
        rcases lt_or_gt_of_ne hd_ne with hlt | hgt
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.exp_lt_exp.mpr hlt))
        · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.exp_lt_exp.mpr hgt))
      refine ⟨(j₁, j₂), hp_mem, (j₁, j₂ + 1), hq_mem, ?_⟩
      simpa only [mul_assoc] using mul_pos (mul_pos hwp hwq) hmono
  rcases hpair with ⟨p₀, hp₀, q₀, hq₀, hpq⟩
  have hterm_nn (p q : ℕ × ℕ) :
      0 ≤ w p * w q * (d p - d q) * (Real.exp (d p) - Real.exp (d q)) := by
    have hprod_nn : 0 ≤ (d p - d q) * (Real.exp (d p) - Real.exp (d q)) := by
      rcases le_total (d p) (d q) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
    simpa only [mul_assoc] using mul_nonneg (mul_nonneg (hw_nn p) (hw_nn q)) hprod_nn
  have hinner_le :
      w p₀ * w q₀ * (d p₀ - d q₀) * (Real.exp (d p₀) - Real.exp (d q₀)) ≤
        ∑ q ∈ S, w p₀ * w q * (d p₀ - d q) * (Real.exp (d p₀) - Real.exp (d q)) :=
    Finset.single_le_sum (fun q _ ↦ hterm_nn p₀ q) hq₀
  have hsum_pos :
      0 < ∑ p ∈ S, ∑ q ∈ S, w p * w q * (d p - d q) * (Real.exp (d p) - Real.exp (d q)) :=
    lt_of_lt_of_le (hpq.trans_le hinner_le)
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hterm_nn p q) hp₀)
  have hdiff_eq :
      (α₁ - α₂) * (threeArmCondMean1 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean1 n₀ n₁ n₂ T α₂ β₂) +
          (β₁ - β₂) * (threeArmCondMean2 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean2 n₀ n₁ n₂ T α₂ β₂) =
        ((∑ p ∈ S, w p * Real.exp (d p) * d p) * (∑ q ∈ S, w q) -
          (∑ p ∈ S, w p * d p) * (∑ q ∈ S, w q * Real.exp (d q))) /
          (threeArmCondZ n₀ n₁ n₂ T α₁ β₁ * threeArmCondZ n₀ n₁ n₂ T α₂ β₂) := by
    have hrearr :
        (α₁ - α₂) * (threeArmCondMean1 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean1 n₀ n₁ n₂ T α₂ β₂) +
            (β₁ - β₂) * (threeArmCondMean2 n₀ n₁ n₂ T α₁ β₁ - threeArmCondMean2 n₀ n₁ n₂ T α₂ β₂) =
          ((α₁ - α₂) * threeArmCondMean1 n₀ n₁ n₂ T α₁ β₁ +
              (β₁ - β₂) * threeArmCondMean2 n₀ n₁ n₂ T α₁ β₁) -
            ((α₁ - α₂) * threeArmCondMean1 n₀ n₁ n₂ T α₂ β₂ +
              (β₁ - β₂) * threeArmCondMean2 n₀ n₁ n₂ T α₂ β₂) := by
      ring
    rw [hrearr, hnum₁, hnum₂, div_sub_div _ _ hZ₁_pos.ne' hZ₂_pos.ne']
    congr 1
    rw [← hZ₂_eq, ← hZ₁_eq]
    ring
  rw [hdiff_eq]
  refine div_pos ?_ (mul_pos hZ₁_pos hZ₂_pos)
  linarith [double_sum_logsumexp_identity S w d]

/-- Directional strict monotonicity of `threeArmCondScore` on informative totals
`0 < T < n₀ + n₁ + n₂`. -/
theorem threeArmCondScore_directional_strict_anti {n₀ n₁ n₂ y₁ y₂ T : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hT0 : 0 < T) (hTN : T < n₀ + n₁ + n₂)
    {α₁ β₁ α₂ β₂ : ℝ} (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    (α₁ - α₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ y₁ y₂ T).1 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ y₁ y₂ T).1) +
      (β₁ - β₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ y₁ y₂ T).2 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ y₁ y₂ T).2) < 0 := by
  rw [threeArmCondScore_of_mem hT0 hTN α₁ β₁, threeArmCondScore_of_mem hT0 hTN α₂ β₂]
  have h := threeArmCondMean_directional_strict hn₀ hn₁ hn₂ hT0 hTN hne
  dsimp only
  linarith

/-! ### 3. Population Score Continuity, Root Uniqueness, and Compact Identifiability -/

/-- Population expected three-arm conditional logistic score `Ψ(α, β) = E[threeArmCondScore ...]`.
-/
noncomputable def popThreeArmCondScore {Ω : Type*} [MeasurableSpace Ω] (n₀ n₁ n₂ : ℕ)
    (P : Measure Ω) (y₁ y₂ T : Ω → ℕ) (α β : ℝ) : ℝ × ℝ :=
  ∫ ω, threeArmCondScore n₀ n₁ n₂ α β (y₁ ω) (y₂ ω) (T ω) ∂P

/-- Unfolding lemma for `popThreeArmCondScore`. -/
lemma popThreeArmCondScore_def {Ω : Type*} [MeasurableSpace Ω] (n₀ n₁ n₂ : ℕ)
    (P : Measure Ω) (y₁ y₂ T : Ω → ℕ) (α β : ℝ) :
    popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α β =
      ∫ ω, threeArmCondScore n₀ n₁ n₂ α β (y₁ ω) (y₂ ω) (T ω) ∂P := by
  rfl

/-- Integrability of the three-arm conditional logistic score vector whenever `(y₁, y₂)` are
integrable and `(y₁, y₂, T)` are `AEMeasurable`. -/
theorem integrable_threeArmCondScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (n₀ n₁ n₂ : ℕ) (α β : ℝ) {y₁ y₂ T : Ω → ℕ}
    (hy₁Meas : AEMeasurable y₁ P) (hy₂Meas : AEMeasurable y₂ P) (hTMeas : AEMeasurable T P)
    (hy₁Int : Integrable (fun ω ↦ (y₁ ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ ω : ℝ)) P) :
    Integrable (fun ω ↦ threeArmCondScore n₀ n₁ n₂ α β (y₁ ω) (y₂ ω) (T ω)) P := by
  let g : ℕ × (ℕ × ℕ) → ℝ × ℝ := fun p ↦ threeArmCondScore n₀ n₁ n₂ α β p.1 p.2.1 p.2.2
  have hMeas : AEStronglyMeasurable
      (fun ω ↦ threeArmCondScore n₀ n₁ n₂ α β (y₁ ω) (y₂ ω) (T ω)) P :=
    (Measurable.of_discrete (f := g)).comp_aemeasurable
      (hy₁Meas.prodMk (hy₂Meas.prodMk hTMeas)) |>.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ ((y₁ ω : ℝ) + (n₁ : ℝ)) + ((y₂ ω : ℝ) + (n₂ : ℝ))) P :=
    (hy₁Int.add (integrable_const (n₁ : ℝ))).add (hy₂Int.add (integrable_const (n₂ : ℝ)))
  refine hdom.mono' hMeas (ae_of_all P fun ω ↦ norm_threeArmCondScore_le n₀ n₁ n₂ α β _ _ _)

/-- Joint continuity of `(α, β) ↦ popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α β`. -/
theorem continuous_popThreeArmCondScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n₀ n₁ n₂ : ℕ} {y₁ y₂ T : Ω → ℕ}
    (hy₁Meas : AEMeasurable y₁ P) (hy₂Meas : AEMeasurable y₂ P) (hTMeas : AEMeasurable T P)
    (hy₁Int : Integrable (fun ω ↦ (y₁ ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ ω : ℝ)) P) :
    Continuous (fun θ : ℝ × ℝ ↦ popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1 θ.2) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun θ : ℝ × ℝ ↦ fun ω ↦ threeArmCondScore n₀ n₁ n₂ θ.1 θ.2 (y₁ ω) (y₂ ω) (T ω))
    (bound := fun ω ↦ ((y₁ ω : ℝ) + (n₁ : ℝ)) + ((y₂ ω : ℝ) + (n₂ : ℝ)))
    (fun θ ↦ (integrable_threeArmCondScore n₀ n₁ n₂ θ.1 θ.2 hy₁Meas hy₂Meas hTMeas
      hy₁Int hy₂Int).aestronglyMeasurable)
    (fun θ ↦ ae_of_all P fun ω ↦ norm_threeArmCondScore_le n₀ n₁ n₂ θ.1 θ.2 _ _ _)
    ((hy₁Int.add (integrable_const (n₁ : ℝ))).add (hy₂Int.add (integrable_const (n₂ : ℝ))))
    (ae_of_all P fun ω ↦ ?_)
  by_cases hω : 0 < T ω ∧ T ω < n₀ + n₁ + n₂
  · simp_rw [threeArmCondScore_of_mem hω.1 hω.2]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.sub (continuous_threeArmCondMean1 hω.2.le)
    · exact continuous_const.sub (continuous_threeArmCondMean2 hω.2.le)
  · simp_rw [threeArmCondScore_of_not_mem hω]
    exact continuous_const

/-- Directional strict anti-monotonicity of `popThreeArmCondScore` whenever informative totals
`0 < T < n₀ + n₁ + n₂` occur with positive probability. -/
theorem popThreeArmCondScore_directional_strict_anti {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₀ n₁ n₂ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {y₁ y₂ T : Ω → ℕ}
    (hy₁Meas : AEMeasurable y₁ P) (hy₂Meas : AEMeasurable y₂ P) (hTMeas : AEMeasurable T P)
    (hy₁Int : Integrable (fun ω ↦ (y₁ ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂})
    {α₁ β₁ α₂ β₂ : ℝ} (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    (α₁ - α₂) *
        ((popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).1 -
          (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).1) +
      (β₁ - β₂) *
        ((popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).2 -
          (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).2) < 0 := by
  have hint₁ := integrable_threeArmCondScore n₀ n₁ n₂ α₁ β₁ hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
  have hint₂ := integrable_threeArmCondScore n₀ n₁ n₂ α₂ β₂ hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
  have hf1 : Integrable (fun ω ↦ (threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).1) P :=
    hint₁.fst
  have hf2 : Integrable (fun ω ↦ (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).1) P :=
    hint₂.fst
  have hs1 : Integrable (fun ω ↦ (threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).2) P :=
    hint₁.snd
  have hs2 : Integrable (fun ω ↦ (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).2) P :=
    hint₂.snd
  have hfst₁ : (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).1 =
      ∫ ω, (threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).1 ∂P :=
    fst_integral hint₁
  have hsnd₁ : (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).2 =
      ∫ ω, (threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).2 ∂P :=
    snd_integral hint₁
  have hfst₂ : (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).1 =
      ∫ ω, (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).1 ∂P :=
    fst_integral hint₂
  have hsnd₂ : (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).2 =
      ∫ ω, (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).2 ∂P :=
    snd_integral hint₂
  let h : Ω → ℝ := fun ω ↦
    -((α₁ - α₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).1 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).1) +
      (β₁ - β₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).2 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).2))
  have hint_h : Integrable h P :=
    (((hf1.sub hf2).const_mul (α₁ - α₂)).add ((hs1.sub hs2).const_mul (β₁ - β₂))).neg
  have hnn : ∀ ω, 0 ≤ h ω := fun ω ↦ by
    dsimp only [h]
    by_cases hω : 0 < T ω ∧ T ω < n₀ + n₁ + n₂
    · exact neg_nonneg.mpr (threeArmCondScore_directional_strict_anti hn₀ hn₁ hn₂ hω.1 hω.2 hne).le
    · simp [threeArmCondScore_of_not_mem hω]
  have hsub : {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂} ⊆ Function.support h := fun ω hω ↦
    ne_of_gt (neg_pos.mpr (threeArmCondScore_directional_strict_anti hn₀ hn₁ hn₂ hω.1 hω.2 hne))
  have hAne : P {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂} ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hPos
    exact lt_irrefl 0 hPos
  have hint_pos : 0 < ∫ ω, h ω ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all P hnn) hint_h).mpr
      (lt_of_lt_of_le (pos_iff_ne_zero.mpr hAne) (measure_mono hsub))
  have hsub1 :
      ∫ ω, ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).1 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).1) ∂P =
        (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).1 -
          (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).1 := by
    rw [integral_sub hf1 hf2, hfst₁, hfst₂]
  have hsub2 :
      ∫ ω, ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).2 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).2) ∂P =
        (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).2 -
          (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).2 := by
    rw [integral_sub hs1 hs2, hsnd₁, hsnd₂]
  have hint_eq :
      ∫ ω, h ω ∂P =
        -((α₁ - α₂) *
            ((popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).1 -
              (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).1) +
          (β₁ - β₂) *
            ((popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₁ β₁).2 -
              (popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α₂ β₂).2)) := by
    have hA : Integrable (fun ω ↦ (α₁ - α₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).1 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).1)) P :=
      (hf1.sub hf2).const_mul _
    have hB : Integrable (fun ω ↦ (β₁ - β₂) *
        ((threeArmCondScore n₀ n₁ n₂ α₁ β₁ (y₁ ω) (y₂ ω) (T ω)).2 -
          (threeArmCondScore n₀ n₁ n₂ α₂ β₂ (y₁ ω) (y₂ ω) (T ω)).2)) P :=
      (hs1.sub hs2).const_mul _
    dsimp only [h]
    rw [integral_neg, integral_add hA hB, integral_const_mul, integral_const_mul, hsub1, hsub2]
  linarith

/-- Under `popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T 0 0 = (0, 0)` and positive informative-dataset
probability, `(α*, β*) = (0, 0)` is the unique root of the three-arm population score
(`sec:stats_proof`). -/
theorem popThreeArmCondScore_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n₀ n₁ n₂ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {y₁ y₂ T : Ω → ℕ}
    (hy₁Meas : AEMeasurable y₁ P) (hy₂Meas : AEMeasurable y₂ P) (hTMeas : AEMeasurable T P)
    (hy₁Int : Integrable (fun ω ↦ (y₁ ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂})
    (hZero : popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T 0 0 = (0, 0)) (α β : ℝ) :
    popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T α β = (0, 0) ↔ (α, β) = (0, 0) := by
  constructor
  · intro hαβ
    by_contra hne
    have hlt := popThreeArmCondScore_directional_strict_anti hn₀ hn₁ hn₂
      hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int hPos hne
    rw [hαβ, hZero] at hlt
    norm_num at hlt
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact hZero

/-- Compact-box identifiability of `(0, 0)` for `popThreeArmCondScore` via
`ProbabilityTheory.hasIdentifiableZero_of_compact`. -/
theorem hasIdentifiableZero_popThreeArmCondScore_box {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₀ n₁ n₂ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {R : ℝ} (hR : 0 < R) {y₁ y₂ T : Ω → ℕ}
    (hy₁Meas : AEMeasurable y₁ P) (hy₂Meas : AEMeasurable y₂ P) (hTMeas : AEMeasurable T P)
    (hy₁Int : Integrable (fun ω ↦ (y₁ ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂})
    (hZero : popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T 0 0 = (0, 0)) :
    let z₀ : Set.Icc (-R) R := ⟨0, neg_nonpos.mpr hR.le, hR.le⟩
    ProbabilityTheory.HasIdentifiableZero
      (fun θ : Set.Icc (-R) R × Set.Icc (-R) R ↦
        popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1.1 θ.2.1)
      (z₀, z₀) := by
  intro z₀
  have : CompactSpace (Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun θ : Set.Icc (-R) R × Set.Icc (-R) R ↦
      popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1.1 θ.2.1) := by
    let f : ℝ × ℝ → ℝ × ℝ := fun θ ↦ popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1 θ.2
    let g : Set.Icc (-R) R × Set.Icc (-R) R → ℝ × ℝ := fun θ ↦ (θ.1.1, θ.2.1)
    have h1 : Continuous f := continuous_popThreeArmCondScore hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
    have h2 : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have hfg : (fun θ : Set.Icc (-R) R × Set.Icc (-R) R ↦
        popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1.1 θ.2.1) = f ∘ g := by
      ext θ <;> rfl
    rw [hfg]
    exact h1.comp h2
  have hZero' : popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T z₀.1 z₀.1 = 0 := by
    simpa [z₀, Prod.mk_zero_zero] using hZero
  have huniq : ∀ θ ≠ (z₀, z₀), popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1.1 θ.2.1 ≠ 0 := by
    intro θ hne hroot
    have hroot' : popThreeArmCondScore n₀ n₁ n₂ P y₁ y₂ T θ.1.1 θ.2.1 = (0, 0) := by
      simpa [Prod.mk_zero_zero] using hroot
    rw [popThreeArmCondScore_eq_zero_iff hn₀ hn₁ hn₂ hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
      hPos hZero] at hroot'
    exact hne (Prod.ext (Subtype.ext (Prod.ext_iff.mp hroot').1)
      (Subtype.ext (Prod.ext_iff.mp hroot').2))
  exact ProbabilityTheory.hasIdentifiableZero_of_compact
    (Θ := Set.Icc (-R) R × Set.Icc (-R) R) (F := ℝ × ℝ) hcont hZero' huniq

end Papers.arxiv_2503_03625
