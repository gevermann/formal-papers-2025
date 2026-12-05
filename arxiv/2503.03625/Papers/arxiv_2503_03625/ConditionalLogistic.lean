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
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2503_03625.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Conditional Logistic Regression Under Misspecification (Appendix S6, Result 1)

This module formalizes the conditional logistic regression theory from Section
`sec:likelihood_of_success` (`eq:constancy`, `eq:ormodel`) and Appendix S6 (`sec:stats_proof`,
Result 1, `eq:clkdi`--`eq:escore1`) of `main_arXiv.tex` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_03625.odds`, `Papers.arxiv_2503_03625.SatisfiesHomogeneousOddsRatio`,
  `Papers.arxiv_2503_03625.SatisfiesThreeArmOddsRatio`: odds and homogeneous log-odds ratio
  models (`eq:ormodel`).
- `Papers.arxiv_2503_03625.binomJointProb`: independent two-arm binomial joint mass,
  nuisance-parameter elimination yielding the noncentral hypergeometric law, and exact
  hypergeometric limit at `α = 0` via `TauCeti.Probability.hypergeometricMeasure` and
  `Nat.add_choose_eq`.
- `Papers.arxiv_2503_03625.condLogisticProb`, `Papers.arxiv_2503_03625.condLogisticLik`,
  `Papers.arxiv_2503_03625.condLogisticLogLik`, `Papers.arxiv_2503_03625.condScore`:
  conditional probability `q(α, T)` (`eq:qmodel`), conditional likelihood (`eq:clkdi`),
  log-likelihood, derivative identities, and `(1 / 4)`-Lipschitz conditional score.
- `Papers.arxiv_2503_03625.result1_twoArm_unconditional`,
  `Papers.arxiv_2503_03625.result1_twoArm_conditional`,
  `Papers.arxiv_2503_03625.result1_maingo_vs_ils`,
  `Papers.arxiv_2503_03625.result1_threeArm_unconditional`,
  `Papers.arxiv_2503_03625.result1_threeArm_conditional`,
  `Papers.arxiv_2503_03625.result1_threeArm_maingo_ils_ims`: Result 1 score-root theorems under
  arbitrary dataset-varying misspecified laws satisfying marginal equality (`eq:constancya`).
- `Papers.arxiv_2503_03625.popCondScore_eq_zero_iff`,
  `Papers.arxiv_2503_03625.hasIdentifiableZero_popCondScore_Icc`,
  `Papers.arxiv_2503_03625.result1_cMLE_consistent`,
  `Papers.arxiv_2503_03625.result1_cMLE_consistent_twoArm`: strict monotonicity, unique root
  `α* = 0`, compact identifiability, and cMLE consistency via
  `PaperLib.Statistics.Asymptotic.MEstimator` and `ProbabilityTheory.strong_law_ae_real`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_03625

/-! ### 1. Odds, Homogeneous Log-Odds Ratio Model, and Conditional Hypergeometric Law -/

/-- Odds of a success probability `p`, defined as `p / (1 - p)` (`sec:likelihood_of_success`). -/
noncomputable def odds (p : ℝ) : ℝ :=
  p / (1 - p)

/-- Unfolding lemma for `odds`. -/
lemma odds_def (p : ℝ) : odds p = p / (1 - p) :=
  rfl

/-- Odds are strictly positive for `p ∈ (0, 1)`. -/
theorem odds_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < odds p :=
  div_pos hp0 (sub_pos.mpr hp1)

/-- Two-arm homogeneous log-odds ratio model (`eq:ormodel`):
`odds pBar / odds pHat = Real.exp α`. -/
def SatisfiesHomogeneousOddsRatio (pBar pHat α : ℝ) : Prop :=
  odds pBar / odds pHat = Real.exp α

/-- Unfolding lemma for `SatisfiesHomogeneousOddsRatio`. -/
lemma satisfiesHomogeneousOddsRatio_def (pBar pHat α : ℝ) :
    SatisfiesHomogeneousOddsRatio pBar pHat α = (odds pBar / odds pHat = Real.exp α) :=
  rfl

/-- Characterization of `SatisfiesHomogeneousOddsRatio`. -/
@[simp]
lemma satisfiesHomogeneousOddsRatio_iff {pBar pHat α : ℝ} :
    SatisfiesHomogeneousOddsRatio pBar pHat α ↔ odds pBar / odds pHat = Real.exp α :=
  Iff.rfl

/-- Three-arm homogeneous log-odds ratio model (`eq:ormodel`) comparing `ILS` and `IMS` against
`MAiNGO`. -/
def SatisfiesThreeArmOddsRatio (pILS pIMS pMAiNGO α β : ℝ) : Prop :=
  odds pILS / odds pMAiNGO = Real.exp α ∧ odds pIMS / odds pMAiNGO = Real.exp β

/-- Unfolding lemma for `SatisfiesThreeArmOddsRatio`. -/
lemma satisfiesThreeArmOddsRatio_def (pILS pIMS pMAiNGO α β : ℝ) :
    SatisfiesThreeArmOddsRatio pILS pIMS pMAiNGO α β =
      (odds pILS / odds pMAiNGO = Real.exp α ∧ odds pIMS / odds pMAiNGO = Real.exp β) :=
  rfl

/-- Characterization of `SatisfiesThreeArmOddsRatio`. -/
@[simp]
lemma satisfiesThreeArmOddsRatio_iff {pILS pIMS pMAiNGO α β : ℝ} :
    SatisfiesThreeArmOddsRatio pILS pIMS pMAiNGO α β ↔
      odds pILS / odds pMAiNGO = Real.exp α ∧ odds pIMS / odds pMAiNGO = Real.exp β :=
  Iff.rfl

/-- Independent two-arm binomial joint probability of observing `(k, T - k)` successes in
`(n₀, n₁)` Bernoulli trials with success probabilities `(p₀, p₁)`. -/
noncomputable def binomJointProb (n₀ n₁ : ℕ) (p₀ p₁ : ℝ) (k T : ℕ) : ℝ :=
  if k ≤ n₀ ∧ k ≤ T ∧ T - k ≤ n₁ then
    ((n₀.choose k : ℝ) * p₀ ^ k * (1 - p₀) ^ (n₀ - k)) *
      ((n₁.choose (T - k) : ℝ) * p₁ ^ (T - k) * (1 - p₁) ^ (n₁ - (T - k)))
  else 0

/-- Unfolding lemma for `binomJointProb`. -/
lemma binomJointProb_def (n₀ n₁ : ℕ) (p₀ p₁ : ℝ) (k T : ℕ) :
    binomJointProb n₀ n₁ p₀ p₁ k T =
      if k ≤ n₀ ∧ k ≤ T ∧ T - k ≤ n₁ then
        ((n₀.choose k : ℝ) * p₀ ^ k * (1 - p₀) ^ (n₀ - k)) *
          ((n₁.choose (T - k) : ℝ) * p₁ ^ (T - k) * (1 - p₁) ^ (n₁ - (T - k)))
      else 0 :=
  rfl

/-- Evaluation of `binomJointProb` on its valid count domain. -/
lemma binomJointProb_of_mem {n₀ n₁ k T : ℕ} (p₀ p₁ : ℝ)
    (hk₀ : k ≤ n₀) (hkT : k ≤ T) (hTk : T - k ≤ n₁) :
    binomJointProb n₀ n₁ p₀ p₁ k T =
      ((n₀.choose k : ℝ) * p₀ ^ k * (1 - p₀) ^ (n₀ - k)) *
        ((n₁.choose (T - k) : ℝ) * p₁ ^ (T - k) * (1 - p₁) ^ (n₁ - (T - k))) := by
  simp [binomJointProb, hk₀, hkT, hTk]

private lemma pow_mul_one_sub_pow_eq_odds {p : ℝ} (hp1 : p < 1) {j n : ℕ} (hjn : j ≤ n) :
    p ^ j * (1 - p) ^ (n - j) = (odds p) ^ j * (1 - p) ^ n := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [odds_def, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero j h1p), mul_assoc,
    ← pow_add, Nat.sub_add_cancel hjn]

private lemma binomJointProb_factor {n₀ n₁ k T : ℕ} {p₀ p₁ α : ℝ}
    (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hOR : SatisfiesHomogeneousOddsRatio p₀ p₁ α)
    (hk₀ : k ≤ n₀) (hkT : k ≤ T) (hTk : T - k ≤ n₁) :
    binomJointProb n₀ n₁ p₀ p₁ k T =
      ((n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) * Real.exp (α * (k : ℝ))) *
        ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (odds p₁) ^ T) := by
  have hp₀eq : odds p₀ = Real.exp α * odds p₁ :=
    (div_eq_iff (odds_pos hp₁0 hp₁1).ne').mp ((satisfiesHomogeneousOddsRatio_iff).mp hOR)
  rw [binomJointProb_of_mem p₀ p₁ hk₀ hkT hTk]
  calc
    ((n₀.choose k : ℝ) * p₀ ^ k * (1 - p₀) ^ (n₀ - k)) *
        ((n₁.choose (T - k) : ℝ) * p₁ ^ (T - k) * (1 - p₁) ^ (n₁ - (T - k)))
        = (n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) *
            ((p₀ ^ k * (1 - p₀) ^ (n₀ - k)) * (p₁ ^ (T - k) * (1 - p₁) ^ (n₁ - (T - k)))) := by
          ring
    _ = (n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) *
          (((odds p₀) ^ k * (1 - p₀) ^ n₀) * ((odds p₁) ^ (T - k) * (1 - p₁) ^ n₁)) := by
          rw [pow_mul_one_sub_pow_eq_odds hp₀1 hk₀, pow_mul_one_sub_pow_eq_odds hp₁1 hTk]
    _ = (n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) *
          ((Real.exp α) ^ k * ((odds p₁) ^ k * (odds p₁) ^ (T - k)) *
            ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁)) := by
          rw [hp₀eq, mul_pow]
          ring
    _ = ((n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) * Real.exp (α * (k : ℝ))) *
          ((1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (odds p₁) ^ T) := by
          rw [← pow_add, Nat.add_sub_of_le hkT, ← Real.exp_nat_mul]
          ring_nf

/-- **Nuisance-parameter elimination (Andersen 1970)**: under the homogeneous log-odds ratio
model `odds p₀ / odds p₁ = exp α`, the conditional probability `P(Y₀ = k | Y₀ + Y₁ = T)`
depends only on `α` and not on the dataset-specific baseline probabilities `(p₀, p₁)`. -/
theorem cond_binomJointProb_eq_noncentralHypergeometric {n₀ n₁ k T : ℕ} {p₀ p₁ α : ℝ}
    (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hOR : SatisfiesHomogeneousOddsRatio p₀ p₁ α)
    (hk₀ : k ≤ n₀) (hkT : k ≤ T) (hTk : T - k ≤ n₁) :
    binomJointProb n₀ n₁ p₀ p₁ k T /
        (∑ j ∈ Finset.range (n₀ + 1),
          if j ≤ T ∧ T - j ≤ n₁ then binomJointProb n₀ n₁ p₀ p₁ j T else 0) =
      ((n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ) * Real.exp (α * (k : ℝ))) /
        (∑ j ∈ Finset.range (n₀ + 1),
          if j ≤ T ∧ T - j ≤ n₁ then
            (n₀.choose j : ℝ) * (n₁.choose (T - j) : ℝ) * Real.exp (α * (j : ℝ))
          else 0) := by
  let C : ℝ := (1 - p₀) ^ n₀ * (1 - p₁) ^ n₁ * (odds p₁) ^ T
  have h1p₀ : 0 < 1 - p₀ := sub_pos.mpr hp₀1
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁1
  have hodds₁ : 0 < odds p₁ := odds_pos hp₁0 hp₁1
  have hC : C ≠ 0 := by positivity
  have hnum := binomJointProb_factor hp₀1 hp₁0 hp₁1 hOR hk₀ hkT hTk
  have hden :
      (∑ j ∈ Finset.range (n₀ + 1),
        if j ≤ T ∧ T - j ≤ n₁ then binomJointProb n₀ n₁ p₀ p₁ j T else 0) =
      (∑ j ∈ Finset.range (n₀ + 1),
        if j ≤ T ∧ T - j ≤ n₁ then
          (n₀.choose j : ℝ) * (n₁.choose (T - j) : ℝ) * Real.exp (α * (j : ℝ))
        else 0) * C := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj₀ : j ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hcond
    · exact binomJointProb_factor hp₀1 hp₁0 hp₁1 hOR hj₀ hcond.1 hcond.2
    · simp
  rw [hnum, hden, mul_div_mul_right _ _ hC]

private lemma sum_range_if_le_eq_sum_range {B M : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j, B < j → f j = 0) :
    ∑ j ∈ Finset.range (B + 1), (if j ≤ M then f j else 0) =
      ∑ j ∈ Finset.range (M + 1), f j := by
  by_cases hMB : M ≤ B
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMB))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    · intro j _ hjM
      exact ite_eq_right_iff.mpr fun hle ↦
        False.elim (hjM (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  · have hBM : B ≤ M := le_of_not_ge hMB
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hBM))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦
        False.elim (h ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hBM))
    · intro j _ hjB
      exact hf j (Nat.lt_of_not_ge fun hle ↦ hjB (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

private lemma sum_range_choose_mul_choose_if (A B M : ℕ) :
    ∑ j ∈ Finset.range (B + 1), (if j ≤ M then A.choose (M - j) * B.choose j else 0) =
      (A + B).choose M := by
  rw [sum_range_if_le_eq_sum_range fun j hj ↦ by simp [Nat.choose_eq_zero_of_lt hj]]
  rw [add_comm A B, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ B.choose i * A.choose j) M]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Vandermonde normalization for the two-arm conditional hypergeometric denominator at `α = 0`. -/
theorem sum_choose_if_eq_add_choose (n₀ n₁ T : ℕ) :
    (∑ j ∈ Finset.range (n₀ + 1),
      if j ≤ T ∧ T - j ≤ n₁ then
        (n₀.choose j : ℝ) * (n₁.choose (T - j) : ℝ) * Real.exp (0 * (j : ℝ))
      else 0) = ((n₀ + n₁).choose T : ℝ) := by
  have hnat :
      (∑ j ∈ Finset.range (n₀ + 1),
        if j ≤ T ∧ T - j ≤ n₁ then n₀.choose j * n₁.choose (T - j) else 0) =
      (n₀ + n₁).choose T := by
    rw [← add_comm n₁ n₀, ← sum_range_choose_mul_choose_if n₁ n₀ T]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjT : j ≤ T
    · by_cases hTj : T - j ≤ n₁
      · simp [hjT, hTj, mul_comm]
      · simp [hjT, hTj, Nat.choose_eq_zero_of_lt (lt_of_not_ge hTj)]
    · simp [hjT]
  rw [← hnat]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- At `α = 0`, the conditional two-arm binomial law equals the canonical hypergeometric measure
`TauCeti.Probability.hypergeometricMeasure (n₀ + n₁) T n₀` (singleton mass and real mass). -/
theorem cond_binomJointProb_zero_eq_hypergeometric {n₀ n₁ k T : ℕ} {p₀ p₁ : ℝ}
    (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hOR : SatisfiesHomogeneousOddsRatio p₀ p₁ 0)
    (hk₀ : k ≤ n₀) (hkT : k ≤ T) (hTk : T - k ≤ n₁) :
    binomJointProb n₀ n₁ p₀ p₁ k T /
        (∑ j ∈ Finset.range (n₀ + 1),
          if j ≤ T ∧ T - j ≤ n₁ then binomJointProb n₀ n₁ p₀ p₁ j T else 0) =
      (TauCeti.Probability.hypergeometricMeasure (n₀ + n₁) T n₀).real {k} ∧
      (TauCeti.Probability.hypergeometricMeasure (n₀ + n₁) T n₀).real {k} =
        (TauCeti.Probability.hypergeometricWeight (n₀ + n₁) T n₀ k).toReal := by
  have hTle : T ≤ n₀ + n₁ := by omega
  have h1 := cond_binomJointProb_eq_noncentralHypergeometric hp₀1 hp₁0 hp₁1 hOR hk₀ hkT hTk
  rw [sum_choose_if_eq_add_choose n₀ n₁ T] at h1
  have hchoose_nat :
      (n₀ + n₁).choose n₀ * (n₀.choose k * n₁.choose (T - k)) =
        (n₀ + n₁).choose T * (T.choose k * (n₀ + n₁ - T).choose (n₀ - k)) := by
    have hmul := Nat.add_choose_mul_choose_mul_choose (i := n₀) (j := n₁) (r := k) (s := T - k) hTk
    have hsymm : (n₀ + n₁ - T).choose (n₁ - (T - k)) = (n₀ + n₁ - T).choose (n₀ - k) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [Nat.add_sub_of_le hkT, hsymm] at hmul
    linarith
  have hchoose_real :
      ((n₀ + n₁).choose n₀ : ℝ) * ((n₀.choose k : ℝ) * (n₁.choose (T - k) : ℝ)) =
        ((n₀ + n₁).choose T : ℝ) * ((T.choose k : ℝ) * ((n₀ + n₁ - T).choose (n₀ - k) : ℝ)) := by
    exact_mod_cast hchoose_nat
  have hden₁ : ((n₀ + n₁).choose T : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hTle
  have hden₂ : ((n₀ + n₁).choose n₀ : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right n₀ n₁)
  have hhg :
      (TauCeti.Probability.hypergeometricMeasure (n₀ + n₁) T n₀).real {k} =
        (T.choose k : ℝ) * ((n₀ + n₁ - T).choose (n₀ - k) : ℝ) / ((n₀ + n₁).choose n₀ : ℝ) := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hTle k]
    simp [hk₀]
  refine ⟨?_, ?_⟩
  · rw [h1, hhg, zero_mul, Real.exp_zero, mul_one, div_eq_div_iff hden₁ hden₂]
    linear_combination hchoose_real
  · rw [MeasureTheory.measureReal_def, TauCeti.Probability.hypergeometricMeasure_singleton hTle k]

/-- Exact conditional mean of `Y₀` given `T` at `α = 0` via
`TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure`. -/
theorem cond_binomJointProb_zero_mean {n₀ n₁ T : ℕ} (hT : T ≤ n₀ + n₁) :
    ∫ x, x ∂((TauCeti.Probability.hypergeometricMeasure (n₀ + n₁) T n₀).map
      (Nat.cast : ℕ → ℝ)) = (n₀ : ℝ) * (T : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) :=
  TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hT (Nat.le_add_right n₀ n₁)

/-! ### 2. Conditional Logistic Probability (`eq:qmodel`), Log-Likelihood, and Score -/

/-- Conditional probability `q(α, T)` (`eq:qmodel`) of observing the single MAiNGO success given
`T` total successes across `1 + m` runs: `exp(α) * T / (exp(α) * T + (m + 1 - T))`. -/
noncomputable def condLogisticProb (m : ℕ) (α : ℝ) (T : ℕ) : ℝ :=
  Real.exp α * (T : ℝ) / (Real.exp α * (T : ℝ) + ((m + 1 - T : ℕ) : ℝ))

/-- Unfolding lemma for `condLogisticProb`. -/
lemma condLogisticProb_def (m : ℕ) (α : ℝ) (T : ℕ) :
    condLogisticProb m α T =
      Real.exp α * (T : ℝ) / (Real.exp α * (T : ℝ) + ((m + 1 - T : ℕ) : ℝ)) :=
  rfl

/-- At `T = 0`, `condLogisticProb m α 0 = 0`. -/
@[simp]
lemma condLogisticProb_zero (m : ℕ) (α : ℝ) : condLogisticProb m α 0 = 0 := by
  simp [condLogisticProb]

/-- At `T = m + 1`, `condLogisticProb m α (m + 1) = 1`. -/
@[simp]
lemma condLogisticProb_succ (m : ℕ) (α : ℝ) : condLogisticProb m α (m + 1) = 1 := by
  rw [condLogisticProb_def, Nat.sub_self, Nat.cast_zero, add_zero]
  exact div_self (by positivity : 0 < Real.exp α * ((m + 1 : ℕ) : ℝ)).ne'

/-- At `α = 0`, `condLogisticProb m 0 T = T / (m + 1)` whenever `T ≤ m + 1`. -/
theorem condLogisticProb_zero_alpha (m T : ℕ) (hT : T ≤ m + 1) :
    condLogisticProb m 0 T = (T : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  rw [condLogisticProb_def, Real.exp_zero, one_mul,
    show (T : ℝ) + ((m + 1 - T : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.add_sub_of_le hT]

/-- Specialization of `cond_binomJointProb_eq_noncentralHypergeometric` to `(n₀ = 1, n₁ = m)`:
for `0 < T < m + 1`, the conditional probability of `Y₀ = 1` equals `condLogisticProb m α T`
(`eq:qmodel`). -/
theorem cond_binomJointProb_one_eq_condLogisticProb {m T : ℕ} {p₀ p₁ α : ℝ}
    (hp₀1 : p₀ < 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hOR : SatisfiesHomogeneousOddsRatio p₀ p₁ α) (hT0 : 0 < T) (hTm : T < m + 1) :
    binomJointProb 1 m p₀ p₁ 1 T /
        (∑ j ∈ Finset.range 2,
          if j ≤ T ∧ T - j ≤ m then binomJointProb 1 m p₀ p₁ j T else 0) =
      condLogisticProb m α T := by
  have hkT : 1 ≤ T := hT0
  have hTk : T - 1 ≤ m := by omega
  rw [cond_binomJointProb_eq_noncentralHypergeometric hp₀1 hp₁0 hp₁1 hOR (le_refl 1) hkT hTk,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hTm_le : T ≤ m := Nat.lt_succ_iff.mp hTm
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.zero_le, hTm_le, and_self, ↓reduceIte, Nat.cast_zero, mul_zero,
    Real.exp_zero, mul_one, hkT, hTk]
  rw [condLogisticProb_def]
  have hchoose_nat : T * m.choose T = (m + 1 - T) * m.choose (T - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT0.ne'
    have ht : m - t = m + 1 - (t + 1) := by omega
    rw [Nat.succ_sub_one, mul_comm (t + 1), mul_comm _ (m.choose t), ← ht]
    exact Nat.choose_succ_right_eq m t
  have hchoose_real : (T : ℝ) * (m.choose T : ℝ) =
      ((m + 1 - T : ℕ) : ℝ) * (m.choose (T - 1) : ℝ) := by
    exact_mod_cast hchoose_nat
  have hc_pos : (0 : ℝ) < (m.choose (T - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : T - 1 ≤ m)
  have hden_pos : 0 < (m.choose T : ℝ) + (m.choose (T - 1) : ℝ) * Real.exp α := by
    have h0 : 0 ≤ (m.choose T : ℝ) := Nat.cast_nonneg _
    have h2 : 0 < (m.choose (T - 1) : ℝ) * Real.exp α := mul_pos hc_pos (Real.exp_pos α)
    linarith
  have hq_pos : 0 < Real.exp α * (T : ℝ) + ((m + 1 - T : ℕ) : ℝ) := by positivity
  rw [div_eq_div_iff hden_pos.ne' hq_pos.ne']
  linear_combination -(Real.exp α) * hchoose_real

/-- Exact logit-shifted sigmoid representation of `condLogisticProb` on `0 < T < m + 1`:
`condLogisticProb m α T = Real.sigmoid (α + Real.log (T / (m + 1 - T)))`. -/
theorem condLogisticProb_eq_sigmoid {m T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    condLogisticProb m α T =
      Real.sigmoid (α + Real.log ((T : ℝ) / ((m + 1 - T : ℕ) : ℝ))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT0
  have hRpos : (0 : ℝ) < ((m + 1 - T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTm)
  rw [condLogisticProb_def, Real.sigmoid_def, neg_add, Real.exp_add, Real.exp_neg,
    Real.exp_neg, Real.exp_log (div_pos hTpos hRpos)]
  field_simp

/-- Strict positivity of `condLogisticProb m α T` for `0 < T < m + 1`. -/
theorem condLogisticProb_pos {m T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    0 < condLogisticProb m α T := by
  rw [condLogisticProb_eq_sigmoid hT0 hTm α]
  exact Real.sigmoid_pos _

/-- Strict upper bound `condLogisticProb m α T < 1` for `0 < T < m + 1`. -/
theorem condLogisticProb_lt_one {m T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    condLogisticProb m α T < 1 := by
  rw [condLogisticProb_eq_sigmoid hT0 hTm α]
  exact Real.sigmoid_lt_one _

/-- Derivative of `α ↦ condLogisticProb m α T` (`L1897`):
`q(α, T) * (1 - q(α, T))`. -/
theorem hasDerivAt_condLogisticProb {m T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    HasDerivAt (fun a ↦ condLogisticProb m a T)
      (condLogisticProb m α T * (1 - condLogisticProb m α T)) α := by
  rw [show (fun a ↦ condLogisticProb m a T) =
      fun a ↦ Real.sigmoid (a + Real.log ((T : ℝ) / ((m + 1 - T : ℕ) : ℝ))) from
    funext (condLogisticProb_eq_sigmoid hT0 hTm), condLogisticProb_eq_sigmoid hT0 hTm α]
  have hs := (Real.hasDerivAt_sigmoid
    (α + Real.log ((T : ℝ) / ((m + 1 - T : ℕ) : ℝ)))).comp α
    ((hasDerivAt_id α).add_const _)
  simpa [Function.comp_def, mul_one] using hs

/-- Strict monotonicity of `α ↦ condLogisticProb m α T` for `0 < T < m + 1`. -/
theorem strictMono_condLogisticProb {m T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) :
    StrictMono (fun a ↦ condLogisticProb m a T) := by
  intro a b hab
  dsimp only
  rw [condLogisticProb_eq_sigmoid hT0 hTm a, condLogisticProb_eq_sigmoid hT0 hTm b]
  exact Real.sigmoid_strictMono (by linarith)

/-- Conditional logistic likelihood (`eq:clkdi`, `L1891`):
`q(α, T) ^ y * (1 - q(α, T)) ^ (1 - y)`. -/
noncomputable def condLogisticLik (m : ℕ) (α : ℝ) (y T : ℕ) : ℝ :=
  condLogisticProb m α T ^ y * (1 - condLogisticProb m α T) ^ (1 - y)

/-- Unfolding lemma for `condLogisticLik`. -/
lemma condLogisticLik_def (m : ℕ) (α : ℝ) (y T : ℕ) :
    condLogisticLik m α y T =
      condLogisticProb m α T ^ y * (1 - condLogisticProb m α T) ^ (1 - y) :=
  rfl

/-- Conditional logistic log-likelihood: `Real.log (condLogisticLik m α y T)`. -/
noncomputable def condLogisticLogLik (m : ℕ) (α : ℝ) (y T : ℕ) : ℝ :=
  Real.log (condLogisticLik m α y T)

/-- Unfolding lemma for `condLogisticLogLik`. -/
lemma condLogisticLogLik_def (m : ℕ) (α : ℝ) (y T : ℕ) :
    condLogisticLogLik m α y T = Real.log (condLogisticLik m α y T) :=
  rfl

/-- Derivative of the conditional logistic log-likelihood (`L1897`):
`(y : ℝ) - condLogisticProb m α T` for `y ∈ {0, 1}` and `0 < T < m + 1`. -/
theorem hasDerivAt_condLogisticLogLik {m y T : ℕ} (hy : y = 0 ∨ y = 1)
    (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    HasDerivAt (fun a ↦ condLogisticLogLik m a y T) ((y : ℝ) - condLogisticProb m α T) α := by
  have hq_pos : 0 < condLogisticProb m α T := condLogisticProb_pos hT0 hTm α
  have h1q_pos : 0 < 1 - condLogisticProb m α T := sub_pos.mpr (condLogisticProb_lt_one hT0 hTm α)
  have hdq := hasDerivAt_condLogisticProb hT0 hTm α
  rcases hy with rfl | rfl
  · rw [show (fun a ↦ condLogisticLogLik m a 0 T) = fun a ↦ Real.log (1 - condLogisticProb m a T)
      from funext fun a ↦ by simp [condLogisticLogLik, condLogisticLik]]
    have h1q : HasDerivAt (fun a ↦ 1 - condLogisticProb m a T)
        (-(condLogisticProb m α T * (1 - condLogisticProb m α T))) α :=
      ((hasDerivAt_const α (1 : ℝ)).sub hdq).congr_deriv (by ring)
    refine (h1q.log h1q_pos.ne').congr_deriv ?_
    rw [Nat.cast_zero, zero_sub]
    field_simp [h1q_pos.ne']
  · rw [show (fun a ↦ condLogisticLogLik m a 1 T) = fun a ↦ Real.log (condLogisticProb m a T)
      from funext fun a ↦ by simp [condLogisticLogLik, condLogisticLik]]
    refine (hdq.log hq_pos.ne').congr_deriv ?_
    rw [Nat.cast_one]
    field_simp [hq_pos.ne']

/-- Conditional logistic score function (`L1900`):
`y - q(α, T)` when `0 < T < m + 1`, and `0` otherwise. -/
noncomputable def condScore (m : ℕ) (α : ℝ) (y T : ℕ) : ℝ :=
  if 0 < T ∧ T < m + 1 then (y : ℝ) - condLogisticProb m α T else 0

/-- Unfolding lemma for `condScore`. -/
lemma condScore_def (m : ℕ) (α : ℝ) (y T : ℕ) :
    condScore m α y T =
      if 0 < T ∧ T < m + 1 then (y : ℝ) - condLogisticProb m α T else 0 :=
  rfl

/-- Evaluation of `condScore` on informative counts `0 < T < m + 1`. -/
@[simp]
lemma condScore_of_mem {m y T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) (α : ℝ) :
    condScore m α y T = (y : ℝ) - condLogisticProb m α T := by
  simp [condScore, hT0, hTm]

/-- Evaluation of `condScore` outside `0 < T < m + 1`. -/
lemma condScore_of_not_mem {m y T : ℕ} (h : ¬ (0 < T ∧ T < m + 1)) (α : ℝ) :
    condScore m α y T = 0 := by
  rw [condScore, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- At `α = 0`, `condScore m 0 y T = y - T / (m + 1)` across both informative (`0 < T < m + 1`)
and boundary (`T = 0`, `T = m + 1`) realizations (`L1924`). -/
theorem condScore_zero_eq_sub_div {m y T : ℕ} (hy : y ≤ 1) (hTy : y ≤ T) (hTm : T - y ≤ m) :
    condScore m 0 y T = (y : ℝ) - (T : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have hT_le : T ≤ m + 1 := by omega
  by_cases hT0 : T = 0
  · have hy0 : y = 0 := by omega
    subst hT0 hy0; simp [condScore]
  · by_cases hTtop : T = m + 1
    · have hy1 : y = 1 := by omega
      subst hTtop hy1
      rw [condScore_of_not_mem (by omega), Nat.cast_one,
        div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), sub_self]
    · rw [condScore_of_mem (Nat.pos_of_ne_zero hT0) (lt_of_le_of_ne hT_le hTtop) 0,
        condLogisticProb_zero_alpha m T hT_le]

/-- Derivative of `α ↦ condScore m α y T`. -/
theorem hasDerivAt_condScore (m y T : ℕ) (α : ℝ) :
    HasDerivAt (fun a ↦ condScore m a y T)
      (if 0 < T ∧ T < m + 1 then
        -(condLogisticProb m α T * (1 - condLogisticProb m α T))
      else 0) α := by
  by_cases h : 0 < T ∧ T < m + 1
  · simp only [h, and_self, ↓reduceIte]
    rw [show (fun a ↦ condScore m a y T) = fun a ↦ (y : ℝ) - condLogisticProb m a T from
      funext (condScore_of_mem h.1 h.2)]
    exact ((hasDerivAt_const α (y : ℝ)).sub (hasDerivAt_condLogisticProb h.1 h.2 α)).congr_deriv
      (by ring)
  · simp only [h, ↓reduceIte]
    rw [show (fun a ↦ condScore m a y T) = fun _ ↦ (0 : ℝ) from
      funext (condScore_of_not_mem h)]
    exact hasDerivAt_const α (0 : ℝ)

/-- Uniform bound `|condScore m α y T| ≤ 1` for binary `y ≤ 1`. -/
theorem abs_condScore_le_one {m : ℕ} (α : ℝ) {y T : ℕ} (hy : y ≤ 1) :
    |condScore m α y T| ≤ 1 := by
  by_cases h : 0 < T ∧ T < m + 1
  · rw [condScore_of_mem h.1 h.2 α]
    have hq0 := condLogisticProb_pos h.1 h.2 α
    have hq1 := condLogisticProb_lt_one h.1 h.2 α
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have hy1 : (y : ℝ) ≤ 1 := by exact_mod_cast hy
    rw [abs_le]; constructor <;> linarith
  · rw [condScore_of_not_mem h α, abs_zero]; exact zero_le_one

/-- `α ↦ condScore m α y T` is `(1 / 4)`-Lipschitz uniformly in `(m, y, T)`. -/
theorem lipschitzWith_condScore (m y T : ℕ) :
    LipschitzWith (1 / 4 : ℝ≥0) (fun a ↦ condScore m a y T) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun a ↦ (hasDerivAt_condScore m y T a).differentiableAt)
    fun a ↦ ?_
  rw [(hasDerivAt_condScore m y T a).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  norm_num
  split_ifs with h
  · have hTm : T < m + 1 := Nat.lt_succ_iff.mpr h.2
    have hq0 : 0 ≤ condLogisticProb m a T := (condLogisticProb_pos h.1 hTm a).le
    have hq1 : condLogisticProb m a T ≤ 1 := (condLogisticProb_lt_one h.1 hTm a).le
    rw [abs_neg, abs_of_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1))]
    linarith [sq_nonneg (condLogisticProb m a T - 1 / 2)]
  · norm_num

/-- `α ↦ condScore m α y T` is strictly decreasing on `0 < T < m + 1`. -/
theorem strictAnti_condScore {m y T : ℕ} (hT0 : 0 < T) (hTm : T < m + 1) :
    StrictAnti (fun a ↦ condScore m a y T) := by
  intro a b hab
  dsimp only
  rw [condScore_of_mem hT0 hTm a, condScore_of_mem hT0 hTm b]
  exact sub_lt_sub_left (strictMono_condLogisticProb hT0 hTm hab) (y : ℝ)

/-! ### 3. Result 1 — Exact Score Root at `0` Under Misspecification (`sec:stats_proof`) -/

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P :=
  (funext fun ω ↦ (Pi.add_apply f g ω).symm) ▸ hf.add hg

private lemma integrable_sub_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω - g ω) P :=
  (funext fun ω ↦ (Pi.sub_apply f g ω).symm) ▸ hf.sub hg

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact integrable_add_fun (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Result 1 (two-arm, unconditional)** (`L1925`--`L1931`): for arbitrary dataset-varying joint
laws of `(YBar, YHat)` satisfying binary bounds `≤ 1` and marginal equality
`E[YHat r] = E[YBar]` (`eq:constancya`), the unconditional expected score at `α = 0` vanishes. -/
theorem result1_twoArm_unconditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {YBar : Ω → ℕ} {YHat : Fin m → Ω → ℕ}
    (hBar : ∀ ω, YBar ω ≤ 1) (hHat : ∀ r ω, YHat r ω ≤ 1)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hHatInt : ∀ r, Integrable (fun ω ↦ (YHat r ω : ℝ)) P)
    (hEq : ∀ r : Fin m, ∫ ω, (YHat r ω : ℝ) ∂P = ∫ ω, (YBar ω : ℝ) ∂P) :
    ∫ ω, condScore m 0 (YBar ω) (YBar ω + ∑ r : Fin m, YHat r ω) ∂P = 0 := by
  let T : Ω → ℕ := fun ω ↦ YBar ω + ∑ r : Fin m, YHat r ω
  have hTm (ω : Ω) : T ω - YBar ω ≤ m := by
    rw [show T ω - YBar ω = ∑ r : Fin m, YHat r ω from Nat.add_sub_cancel_left _ _]
    exact (Finset.sum_le_sum fun r _ ↦ hHat r ω).trans (by simp)
  have hscore (ω : Ω) : condScore m 0 (YBar ω) (T ω) =
      (YBar ω : ℝ) - ((YBar ω : ℝ) + ∑ r : Fin m, (YHat r ω : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    rw [condScore_zero_eq_sub_div (hBar ω) (Nat.le_add_right _ _) (hTm ω)]
    simp only [Nat.cast_add, Nat.cast_sum]
  have hsum_int : Integrable (fun ω ↦ ∑ r : Fin m, (YHat r ω : ℝ)) P :=
    integrable_finset_sum_fun Finset.univ fun r _ ↦ hHatInt r
  have hadd_int := integrable_add_fun hBarInt hsum_int
  rw [integral_congr_ae (ae_of_all P hscore), integral_sub hBarInt (hadd_int.div_const _),
    integral_div, integral_add hBarInt hsum_int,
    integral_finset_sum_fun Finset.univ fun r _ ↦ hHatInt r]
  simp_rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp [hm1]
  ring

/-- **Result 1 (two-arm, conditional)** (`eq:escore1`, `L1921`--`L1924`): conditioning on
informative counts `0 < T < m + 1`, the expected score at `α = 0` vanishes under any
misspecified joint distribution satisfying `eq:constancya`. -/
theorem result1_twoArm_conditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {YBar : Ω → ℕ} {YHat : Fin m → Ω → ℕ}
    (hBar : ∀ ω, YBar ω ≤ 1) (hHat : ∀ r ω, YHat r ω ≤ 1)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hHatInt : ∀ r, Integrable (fun ω ↦ (YHat r ω : ℝ)) P)
    (hEq : ∀ r : Fin m, ∫ ω, (YHat r ω : ℝ) ∂P = ∫ ω, (YBar ω : ℝ) ∂P)
    (hA : MeasurableSet
      {ω | 0 < YBar ω + ∑ r : Fin m, YHat r ω ∧ YBar ω + ∑ r : Fin m, YHat r ω < m + 1})
    (hPA : P
      {ω | 0 < YBar ω + ∑ r : Fin m, YHat r ω ∧
        YBar ω + ∑ r : Fin m, YHat r ω < m + 1} ≠ 0) :
    let T := fun ω ↦ YBar ω + ∑ r : Fin m, YHat r ω
    IsProbabilityMeasure P[|{ω | 0 < T ω ∧ T ω < m + 1}] ∧
      ∫ ω, condScore m 0 (YBar ω) (T ω) ∂P[|{ω | 0 < T ω ∧ T ω < m + 1}] = 0 := by
  intro T
  let A : Set Ω := {ω | 0 < T ω ∧ T ω < m + 1}
  refine ⟨cond_isProbabilityMeasure hPA, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hA]
  have hind : A.indicator (fun ω ↦ condScore m 0 (YBar ω) (T ω)) =
      fun ω ↦ condScore m 0 (YBar ω) (T ω) := by
    ext ω
    by_cases hω : ω ∈ A
    · exact Set.indicator_of_mem hω _
    · rw [Set.indicator_of_notMem hω, condScore_of_not_mem hω 0]
  rw [hind, result1_twoArm_unconditional hBar hHat hBarInt hHatInt hEq, smul_zero]

/-- **Result 1 for MAiNGO vs ILS (`m = 31`, `31 + 1`)** (`eq:escore1`): explicit specialization
matching the paper's `1` MAiNGO run and `31` ILS runs per dataset. -/
theorem result1_maingo_vs_ils {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {YMAiNGO : Ω → ℕ} {YILS : Fin 31 → Ω → ℕ}
    (hMA : ∀ ω, YMAiNGO ω ≤ 1) (hILS : ∀ r ω, YILS r ω ≤ 1)
    (hMAInt : Integrable (fun ω ↦ (YMAiNGO ω : ℝ)) P)
    (hILSInt : ∀ r, Integrable (fun ω ↦ (YILS r ω : ℝ)) P)
    (hEq : ∀ r : Fin 31, ∫ ω, (YILS r ω : ℝ) ∂P = ∫ ω, (YMAiNGO ω : ℝ) ∂P)
    (hA : MeasurableSet
      {ω | 0 < YMAiNGO ω + ∑ r : Fin 31, YILS r ω ∧
        YMAiNGO ω + ∑ r : Fin 31, YILS r ω < 31 + 1})
    (hPA : P
      {ω | 0 < YMAiNGO ω + ∑ r : Fin 31, YILS r ω ∧
        YMAiNGO ω + ∑ r : Fin 31, YILS r ω < 31 + 1} ≠ 0) :
    let T := fun ω ↦ YMAiNGO ω + ∑ r : Fin 31, YILS r ω
    IsProbabilityMeasure P[|{ω | 0 < T ω ∧ T ω < 31 + 1}] ∧
      ∫ ω, condScore 31 0 (YMAiNGO ω) (T ω) ∂P = 0 ∧
      ∫ ω, condScore 31 0 (YMAiNGO ω) (T ω) ∂P[|{ω | 0 < T ω ∧ T ω < 31 + 1}] = 0 :=
  ⟨cond_isProbabilityMeasure hPA,
   result1_twoArm_unconditional hMA hILS hMAInt hILSInt hEq,
   (result1_twoArm_conditional hMA hILS hMAInt hILSInt hEq hA hPA).2⟩

/-- **Correctly-specified model score identity (`L1912`--`L1914`)**: if the conditional
expectation of `YBar` given `T = t` equals `condLogisticProb m αStar t` for every
`t ∈ {1, ..., m}`, then both the unconditional and conditional expected scores at `αStar` vanish. -/
theorem condScore_integral_eq_zero_of_correct_model {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {αStar : ℝ} {YBar T : Ω → ℕ}
    (hT : Measurable T) (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hModel : ∀ t ∈ Finset.Icc 1 m,
      ∫ ω in {ω | T ω = t}, (YBar ω : ℝ) ∂P = condLogisticProb m αStar t * P.real {ω | T ω = t})
    (hPA : P {ω | 0 < T ω ∧ T ω < m + 1} ≠ 0) :
    let A : Set Ω := {ω | 0 < T ω ∧ T ω < m + 1}
    IsProbabilityMeasure P[|A] ∧
      ∫ ω, condScore m αStar (YBar ω) (T ω) ∂P = 0 ∧
      ∫ ω, condScore m αStar (YBar ω) (T ω) ∂P[|A] = 0 := by
  intro A
  have hA_eq : A = ⋃ t ∈ Finset.Icc 1 m, {ω | T ω = t} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨T ω, ⟨h.1, Nat.lt_succ_iff.mp h.2⟩, rfl⟩,
      fun ⟨t, ht, htω⟩ ↦ htω ▸ ⟨ht.1, Nat.lt_succ_of_le ht.2⟩⟩
  have hfib_meas : ∀ t ∈ Finset.Icc 1 m, MeasurableSet {ω | T ω = t} :=
    fun t _ ↦ hT (MeasurableSet.singleton t)
  have hfib_disj :
      Set.Pairwise (↑(Finset.Icc 1 m)) (Function.onFun Disjoint fun t ↦ {ω | T ω = t}) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hfib_int : ∀ t ∈ Finset.Icc 1 m,
      IntegrableOn (fun ω ↦ condScore m αStar (YBar ω) (T ω)) {ω | T ω = t} P := fun t ht ↦ by
    have ht' := Finset.mem_Icc.mp ht
    refine (integrable_sub_fun hBarInt
      (integrable_const (condLogisticProb m αStar t))).integrableOn.congr_fun
      (fun ω hω ↦ ?_) (hfib_meas t ht)
    change T ω = t at hω
    rw [hω, condScore_of_mem ht'.1 (Nat.lt_succ_of_le ht'.2) αStar]
  have h_set_int : ∫ ω in A, condScore m αStar (YBar ω) (T ω) ∂P = 0 := by
    rw [hA_eq, integral_biUnion_finset (Finset.Icc 1 m) hfib_meas hfib_disj hfib_int]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := Finset.mem_Icc.mp ht
    rw [setIntegral_congr_fun (hfib_meas t ht) fun ω (hω : T ω = t) ↦
        by rw [hω, condScore_of_mem ht'.1 (Nat.lt_succ_of_le ht'.2) αStar],
      integral_sub hBarInt.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (P.real _), hModel t ht, sub_self]
  have h_uncond : ∫ ω, condScore m αStar (YBar ω) (T ω) ∂P = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun ω hω ↦
      condScore_of_not_mem hω αStar]
    exact h_set_int
  exact ⟨cond_isProbabilityMeasure hPA, h_uncond,
    by rw [ProbabilityTheory.cond, integral_smul_measure, h_set_int, smul_zero]⟩

/-- Three-arm noncentral trivariate hypergeometric normalizing constant `Z(T; α, β)` for
counts `(n₀, n₁, n₂)` (e.g., `(1, 31, 31)` for MAiNGO, ILS, IMS). -/
noncomputable def threeArmCondZ (n₀ n₁ n₂ T : ℕ) (α β : ℝ) : ℝ :=
  ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
    if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
      (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
        Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
    else 0

/-- Unfolding lemma for `threeArmCondZ`. -/
lemma threeArmCondZ_def (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondZ n₀ n₁ n₂ T α β =
      ∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
            Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
        else 0 :=
  rfl

/-- Conditional expectation of arm 1 successes (`ILS`) given total count `T` under the three-arm
homogeneous log-odds ratio model (`eq:ormodel`). -/
noncomputable def threeArmCondMean1 (n₀ n₁ n₂ T : ℕ) (α β : ℝ) : ℝ :=
  (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
    if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
      (k₁ : ℝ) * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
        (n₂.choose k₂ : ℝ) * Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
    else 0) / threeArmCondZ n₀ n₁ n₂ T α β

/-- Unfolding lemma for `threeArmCondMean1`. -/
lemma threeArmCondMean1_def (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean1 n₀ n₁ n₂ T α β =
      (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          (k₁ : ℝ) * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
            (n₂.choose k₂ : ℝ) * Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
        else 0) / threeArmCondZ n₀ n₁ n₂ T α β :=
  rfl

/-- Conditional expectation of arm 2 successes (`IMS`) given total count `T` under the three-arm
homogeneous log-odds ratio model (`eq:ormodel`). -/
noncomputable def threeArmCondMean2 (n₀ n₁ n₂ T : ℕ) (α β : ℝ) : ℝ :=
  (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
    if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
      (k₂ : ℝ) * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
        (n₂.choose k₂ : ℝ) * Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
    else 0) / threeArmCondZ n₀ n₁ n₂ T α β

/-- Unfolding lemma for `threeArmCondMean2`. -/
lemma threeArmCondMean2_def (n₀ n₁ n₂ T : ℕ) (α β : ℝ) :
    threeArmCondMean2 n₀ n₁ n₂ T α β =
      (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          (k₂ : ℝ) * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
            (n₂.choose k₂ : ℝ) * Real.exp (α * (k₁ : ℝ) + β * (k₂ : ℝ))
        else 0) / threeArmCondZ n₀ n₁ n₂ T α β :=
  rfl

/-- Three-arm conditional logistic score vector `(y₁ - μ₁(α, β, T), y₂ - μ₂(α, β, T))` on
informative totals `0 < T < n₀ + n₁ + n₂`, and `(0, 0)` otherwise. -/
noncomputable def threeArmCondScore (n₀ n₁ n₂ : ℕ) (α β : ℝ) (y₁ y₂ T : ℕ) : ℝ × ℝ :=
  if 0 < T ∧ T < n₀ + n₁ + n₂ then
    ((y₁ : ℝ) - threeArmCondMean1 n₀ n₁ n₂ T α β,
      (y₂ : ℝ) - threeArmCondMean2 n₀ n₁ n₂ T α β)
  else (0, 0)

/-- Unfolding lemma for `threeArmCondScore`. -/
lemma threeArmCondScore_def (n₀ n₁ n₂ : ℕ) (α β : ℝ) (y₁ y₂ T : ℕ) :
    threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ T =
      if 0 < T ∧ T < n₀ + n₁ + n₂ then
        ((y₁ : ℝ) - threeArmCondMean1 n₀ n₁ n₂ T α β,
          (y₂ : ℝ) - threeArmCondMean2 n₀ n₁ n₂ T α β)
      else (0, 0) :=
  rfl

/-- Evaluation of `threeArmCondScore` on informative totals `0 < T < n₀ + n₁ + n₂`. -/
@[simp]
lemma threeArmCondScore_of_mem {n₀ n₁ n₂ y₁ y₂ T : ℕ}
    (hT0 : 0 < T) (hTN : T < n₀ + n₁ + n₂) (α β : ℝ) :
    threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ T =
      ((y₁ : ℝ) - threeArmCondMean1 n₀ n₁ n₂ T α β,
        (y₂ : ℝ) - threeArmCondMean2 n₀ n₁ n₂ T α β) := by
  simp [threeArmCondScore, hT0, hTN]

/-- Evaluation of `threeArmCondScore` outside `0 < T < n₀ + n₁ + n₂`. -/
lemma threeArmCondScore_of_not_mem {n₀ n₁ n₂ y₁ y₂ T : ℕ}
    (h : ¬ (0 < T ∧ T < n₀ + n₁ + n₂)) (α β : ℝ) :
    threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ T = (0, 0) := by
  rw [threeArmCondScore, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

private lemma sum_range_mul_choose_mul_choose_if (A B M : ℕ) (hM : 0 < M) :
    ∑ j ∈ Finset.range (B + 1),
        (if j ≤ M then j * A.choose (M - j) * B.choose j else 0) =
      B * (A + B - 1).choose (M - 1) := by
  rw [sum_range_if_le_eq_sum_range fun j hj ↦ by simp [Nat.choose_eq_zero_of_lt hj]]
  have h := Nat.sum_range_descFactorial_mul_choose_mul_choose (m := 1) hM B A
  simp only [Nat.descFactorial_one, add_comm B A] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma threeArm_inner_sum_nat (n₀ n₂ r T : ℕ) :
    (∑ k₂ ∈ Finset.range (n₂ + 1),
      if r + k₂ ≤ T ∧ T - (r + k₂) ≤ n₀ then
        n₀.choose (T - (r + k₂)) * n₂.choose k₂
      else 0) =
    if r ≤ T then (n₀ + n₂).choose (T - r) else 0 := by
  by_cases hrT : r ≤ T
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hrT),
      ← sum_range_choose_mul_choose_if n₀ n₂ (T - r)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hsub : T - (r + k₂) = (T - r) - k₂ := by omega
    by_cases hk₂ : k₂ ≤ T - r
    · by_cases hno : (T - r) - k₂ ≤ n₀
      · simp [show r + k₂ ≤ T by omega, hsub, hno, hk₂]
      · simp [show r + k₂ ≤ T by omega, show ¬ T - (r + k₂) ≤ n₀ by omega, hk₂,
          Nat.choose_eq_zero_of_lt (lt_of_not_ge hno)]
    · simp [show ¬ r + k₂ ≤ T by omega, hk₂]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrT h)]
    exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [show ¬ r + k₂ ≤ T by omega]

private lemma threeArm_double_sum_nat (g : ℕ → ℕ) (n₀ n₁ n₂ T : ℕ) :
    (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
      if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
        g k₁ * n₀.choose (T - (k₁ + k₂)) * n₁.choose k₁ * n₂.choose k₂
      else 0) =
    ∑ k₁ ∈ Finset.range (n₁ + 1),
      if k₁ ≤ T then g k₁ * (n₀ + n₂).choose (T - k₁) * n₁.choose k₁ else 0 := by
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have hfactor :
      (∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          g k₁ * n₀.choose (T - (k₁ + k₂)) * n₁.choose k₁ * n₂.choose k₂
        else 0) =
      (∑ k₂ ∈ Finset.range (n₂ + 1),
        if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
          n₀.choose (T - (k₁ + k₂)) * n₂.choose k₂
        else 0) * (g k₁ * n₁.choose k₁) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by split_ifs <;> ring
  rw [hfactor, threeArm_inner_sum_nat]
  split_ifs <;> ring

/-- Three-arm Vandermonde normalization at `(α, β) = (0, 0)`:
`threeArmCondZ n₀ n₁ n₂ T 0 0 = (n₀ + n₁ + n₂).choose T`. -/
theorem threeArmCondZ_zero (n₀ n₁ n₂ T : ℕ) :
    threeArmCondZ n₀ n₁ n₂ T 0 0 = ((n₀ + n₁ + n₂).choose T : ℝ) := by
  have hnat := threeArm_double_sum_nat (fun _ ↦ 1) n₀ n₁ n₂ T
  simp only [one_mul] at hnat
  rw [sum_range_choose_mul_choose_if (n₀ + n₂) n₁ T, Nat.add_right_comm] at hnat
  rw [threeArmCondZ_def, ← hnat]
  push_cast
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  split_ifs <;> simp

/-- At `(α, β) = (0, 0)`, the conditional model expectation for arm 1 (`ILS`) equals
`n₁ * T / (n₀ + n₁ + n₂)`. -/
theorem threeArmCondMean1_zero {n₀ n₁ n₂ T : ℕ} (hT : T ≤ n₀ + n₁ + n₂)
    (hN : 0 < n₀ + n₁ + n₂) :
    threeArmCondMean1 n₀ n₁ n₂ T 0 0 =
      (n₁ : ℝ) * (T : ℝ) / ((n₀ + n₁ + n₂ : ℕ) : ℝ) := by
  rw [threeArmCondMean1_def, threeArmCondZ_zero]
  by_cases hT0 : T = 0
  · subst hT0
    have hnum0 :
        (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          if k₁ + k₂ ≤ 0 ∧ 0 - (k₁ + k₂) ≤ n₀ then
            (k₁ : ℝ) * (n₀.choose (0 - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
              (n₂.choose k₂ : ℝ) * Real.exp (0 * (k₁ : ℝ) + 0 * (k₂ : ℝ))
          else 0) = 0 :=
      Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
        split_ifs with h
        · simp [show k₁ = 0 by omega]
        · rfl
    rw [hnum0, zero_div, Nat.cast_zero, mul_zero, zero_div]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    have hnat := threeArm_double_sum_nat id n₀ n₁ n₂ T
    dsimp only [id_eq] at hnat
    rw [sum_range_mul_choose_mul_choose_if (n₀ + n₂) n₁ T hTpos, Nat.add_right_comm] at hnat
    have hcast :
        (∑ k₁ ∈ Finset.range (n₁ + 1), ∑ k₂ ∈ Finset.range (n₂ + 1),
          if k₁ + k₂ ≤ T ∧ T - (k₁ + k₂) ≤ n₀ then
            (k₁ : ℝ) * (n₀.choose (T - (k₁ + k₂)) : ℝ) * (n₁.choose k₁ : ℝ) *
              (n₂.choose k₂ : ℝ) * Real.exp (0 * (k₁ : ℝ) + 0 * (k₂ : ℝ))
          else 0) = ((n₁ * (n₀ + n₁ + n₂ - 1).choose (T - 1) : ℕ) : ℝ) := by
      rw [← hnat]
      push_cast
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      split_ifs <;> simp
    have hrelR : (T : ℝ) * ((n₀ + n₁ + n₂).choose T : ℝ) =
        ((n₀ + n₁ + n₂ : ℕ) : ℝ) * ((n₀ + n₁ + n₂ - 1).choose (T - 1) : ℝ) := by
      exact_mod_cast (by simpa [Nat.descFactorial_one] using
        Nat.descFactorial_mul_choose (m := 1) hTpos (n₀ + n₁ + n₂))
    have hden₁ : ((n₀ + n₁ + n₂).choose T : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero hT
    have hden₂ : ((n₀ + n₁ + n₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hcast, div_eq_div_iff hden₁ hden₂]
    push_cast at hrelR ⊢
    linear_combination -(n₁ : ℝ) * hrelR

/-- At `(α, β) = (0, 0)`, the conditional model expectation for arm 2 (`IMS`) equals
`n₂ * T / (n₀ + n₁ + n₂)`. -/
theorem threeArmCondMean2_zero {n₀ n₁ n₂ T : ℕ} (hT : T ≤ n₀ + n₁ + n₂)
    (hN : 0 < n₀ + n₁ + n₂) :
    threeArmCondMean2 n₀ n₁ n₂ T 0 0 =
      (n₂ : ℝ) * (T : ℝ) / ((n₀ + n₁ + n₂ : ℕ) : ℝ) := by
  have hM_comm : threeArmCondMean2 n₀ n₁ n₂ T 0 0 = threeArmCondMean1 n₀ n₂ n₁ T 0 0 := by
    rw [threeArmCondMean2_def, threeArmCondMean1_def, threeArmCondZ_zero, threeArmCondZ_zero,
      add_right_comm n₀ n₁ n₂]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [add_comm k₁ k₂]
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one]
    split_ifs <;> ring
  rw [hM_comm, threeArmCondMean1_zero (by omega) (by omega), add_right_comm n₀ n₂ n₁]

/-- At `(α, β) = (0, 0)`, `threeArmCondScore n₀ n₁ n₂ 0 0 y₁ y₂ (y₀ + y₁ + y₂)` agrees with
`(y₁ - n₁ * T / N, y₂ - n₂ * T / N)` across both informative (`0 < T < N`) and boundary
(`T = 0`, `T = N`) realizations. -/
theorem threeArmCondScore_zero_eq_sub_div {n₀ n₁ n₂ y₀ y₁ y₂ : ℕ}
    (hy₀ : y₀ ≤ n₀) (hy₁ : y₁ ≤ n₁) (hy₂ : y₂ ≤ n₂) (hN : 0 < n₀ + n₁ + n₂) :
    let T := y₀ + y₁ + y₂
    threeArmCondScore n₀ n₁ n₂ 0 0 y₁ y₂ T =
      ((y₁ : ℝ) - (n₁ : ℝ) * (T : ℝ) / ((n₀ + n₁ + n₂ : ℕ) : ℝ),
        (y₂ : ℝ) - (n₂ : ℝ) * (T : ℝ) / ((n₀ + n₁ + n₂ : ℕ) : ℝ)) := by
  intro T
  have hTle : T ≤ n₀ + n₁ + n₂ := by omega
  by_cases hT0 : T = 0
  · rw [threeArmCondScore_of_not_mem (by omega) 0 0, hT0, show y₁ = 0 by omega,
      show y₂ = 0 by omega]
    simp
  · by_cases hTtop : T = n₀ + n₁ + n₂
    · have hNne : ((n₀ + n₁ + n₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [threeArmCondScore_of_not_mem (by omega) 0 0, hTtop, show y₁ = n₁ by omega,
        show y₂ = n₂ by omega]
      ext <;> dsimp <;> field_simp [hNne] <;> ring
    · rw [threeArmCondScore_of_mem (Nat.pos_of_ne_zero hT0) (lt_of_le_of_ne hTle hTtop) 0 0,
        threeArmCondMean1_zero hTle hN, threeArmCondMean2_zero hTle hN]

/-- **Result 1 (three-arm, unconditional)** (`eq:constancya` + `eq:ormodel`): for arbitrary
dataset-varying joint laws of `(Y₀, Y₁, Y₂)` with equal marginal probabilities `p`, both
components of the three-arm conditional logistic score at `(α, β) = (0, 0)` have expectation
`0`. -/
theorem result1_threeArm_unconditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₀ n₁ n₂ : ℕ} (hN : 0 < n₀ + n₁ + n₂)
    {Y₀ : Fin n₀ → Ω → ℕ} {Y₁ : Fin n₁ → Ω → ℕ} {Y₂ : Fin n₂ → Ω → ℕ} {p : ℝ}
    (h₀ : ∀ r ω, Y₀ r ω ≤ 1) (h₁ : ∀ r ω, Y₁ r ω ≤ 1) (h₂ : ∀ r ω, Y₂ r ω ≤ 1)
    (hInt₀ : ∀ r, Integrable (fun ω ↦ (Y₀ r ω : ℝ)) P)
    (hInt₁ : ∀ r, Integrable (fun ω ↦ (Y₁ r ω : ℝ)) P)
    (hInt₂ : ∀ r, Integrable (fun ω ↦ (Y₂ r ω : ℝ)) P)
    (hEq₀ : ∀ r, ∫ ω, (Y₀ r ω : ℝ) ∂P = p)
    (hEq₁ : ∀ r, ∫ ω, (Y₁ r ω : ℝ) ∂P = p)
    (hEq₂ : ∀ r, ∫ ω, (Y₂ r ω : ℝ) ∂P = p) :
    let y₁ := fun ω ↦ ∑ r : Fin n₁, Y₁ r ω
    let y₂ := fun ω ↦ ∑ r : Fin n₂, Y₂ r ω
    let T := fun ω ↦ (∑ r : Fin n₀, Y₀ r ω) + y₁ ω + y₂ ω
    ∫ ω, threeArmCondScore n₀ n₁ n₂ 0 0 (y₁ ω) (y₂ ω) (T ω) ∂P = (0, 0) := by
  intro y₁ y₂ T
  have hscore (ω : Ω) := threeArmCondScore_zero_eq_sub_div (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)
    ((Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ h₀ r ω).trans (by simp))
    ((Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ h₁ r ω).trans (by simp))
    ((Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ h₂ r ω).trans (by simp)) hN
  have hInty₀ := integrable_finset_sum_fun Finset.univ fun r _ ↦ hInt₀ r
  have hInty₁ : Integrable (fun ω ↦ (y₁ ω : ℝ)) P := by
    simpa [y₁, Nat.cast_sum] using integrable_finset_sum_fun Finset.univ fun r _ ↦ hInt₁ r
  have hInty₂ : Integrable (fun ω ↦ (y₂ ω : ℝ)) P := by
    simpa [y₂, Nat.cast_sum] using integrable_finset_sum_fun Finset.univ fun r _ ↦ hInt₂ r
  have hInt01 := integrable_add_fun hInty₀ hInty₁
  have hTeq : (fun ω ↦ (T ω : ℝ)) =
      fun ω ↦ (∑ r : Fin n₀, (Y₀ r ω : ℝ)) + (y₁ ω : ℝ) + (y₂ ω : ℝ) :=
    funext fun ω ↦ by simp [T, Nat.cast_add, Nat.cast_sum]
  have hIntT : Integrable (fun ω ↦ (T ω : ℝ)) P := hTeq ▸ integrable_add_fun hInt01 hInty₂
  have hc₁ := integrable_sub_fun hInty₁
    ((hIntT.const_mul (n₁ : ℝ)).div_const ((n₀ + n₁ + n₂ : ℕ) : ℝ))
  have hc₂ := integrable_sub_fun hInty₂
    ((hIntT.const_mul (n₂ : ℝ)).div_const ((n₀ + n₁ + n₂ : ℕ) : ℝ))
  have hint_y₀ : ∫ ω, ∑ r : Fin n₀, (Y₀ r ω : ℝ) ∂P = (n₀ : ℝ) * p := by
    rw [integral_finset_sum_fun Finset.univ fun r _ ↦ hInt₀ r]; simp [hEq₀]
  have hint_y₁ : ∫ ω, (y₁ ω : ℝ) ∂P = (n₁ : ℝ) * p := by
    simp_rw [y₁, Nat.cast_sum]; rw [integral_finset_sum_fun Finset.univ fun r _ ↦ hInt₁ r]
    simp [hEq₁]
  have hint_y₂ : ∫ ω, (y₂ ω : ℝ) ∂P = (n₂ : ℝ) * p := by
    simp_rw [y₂, Nat.cast_sum]; rw [integral_finset_sum_fun Finset.univ fun r _ ↦ hInt₂ r]
    simp [hEq₂]
  have hint_T : ∫ ω, (T ω : ℝ) ∂P = ((n₀ + n₁ + n₂ : ℕ) : ℝ) * p := by
    rw [hTeq, integral_add hInt01 hInty₂, integral_add hInty₀ hInty₁, hint_y₀, hint_y₁, hint_y₂]
    push_cast; ring
  have hNne : ((n₀ + n₁ + n₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [integral_congr_ae (ae_of_all P hscore), integral_pair hc₁ hc₂]
  ext <;> dsimp <;>
    rw [integral_sub (by assumption) ((hIntT.const_mul _).div_const _), integral_div,
      integral_const_mul, hint_T]
  · rw [hint_y₁]; field_simp [hNne]; ring
  · rw [hint_y₂]; field_simp [hNne]; ring

/-- **Result 1 (three-arm, conditional)** (`eq:constancya` + `eq:ormodel`): conditioning on
informative totals `0 < T < n₀ + n₁ + n₂`, both components of the three-arm conditional
logistic score at `(α, β) = (0, 0)` vanish in expectation. -/
theorem result1_threeArm_conditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n₀ n₁ n₂ : ℕ} (hN : 0 < n₀ + n₁ + n₂)
    {Y₀ : Fin n₀ → Ω → ℕ} {Y₁ : Fin n₁ → Ω → ℕ} {Y₂ : Fin n₂ → Ω → ℕ} {p : ℝ}
    (h₀ : ∀ r ω, Y₀ r ω ≤ 1) (h₁ : ∀ r ω, Y₁ r ω ≤ 1) (h₂ : ∀ r ω, Y₂ r ω ≤ 1)
    (hInt₀ : ∀ r, Integrable (fun ω ↦ (Y₀ r ω : ℝ)) P)
    (hInt₁ : ∀ r, Integrable (fun ω ↦ (Y₁ r ω : ℝ)) P)
    (hInt₂ : ∀ r, Integrable (fun ω ↦ (Y₂ r ω : ℝ)) P)
    (hEq₀ : ∀ r, ∫ ω, (Y₀ r ω : ℝ) ∂P = p)
    (hEq₁ : ∀ r, ∫ ω, (Y₁ r ω : ℝ) ∂P = p)
    (hEq₂ : ∀ r, ∫ ω, (Y₂ r ω : ℝ) ∂P = p)
    (hA : MeasurableSet
      {ω | 0 < (∑ r : Fin n₀, Y₀ r ω) + (∑ r : Fin n₁, Y₁ r ω) + (∑ r : Fin n₂, Y₂ r ω) ∧
        (∑ r : Fin n₀, Y₀ r ω) + (∑ r : Fin n₁, Y₁ r ω) + (∑ r : Fin n₂, Y₂ r ω) <
          n₀ + n₁ + n₂})
    (hPA : P
      {ω | 0 < (∑ r : Fin n₀, Y₀ r ω) + (∑ r : Fin n₁, Y₁ r ω) + (∑ r : Fin n₂, Y₂ r ω) ∧
        (∑ r : Fin n₀, Y₀ r ω) + (∑ r : Fin n₁, Y₁ r ω) + (∑ r : Fin n₂, Y₂ r ω) <
          n₀ + n₁ + n₂} ≠ 0) :
    let y₁ := fun ω ↦ ∑ r : Fin n₁, Y₁ r ω
    let y₂ := fun ω ↦ ∑ r : Fin n₂, Y₂ r ω
    let T := fun ω ↦ (∑ r : Fin n₀, Y₀ r ω) + y₁ ω + y₂ ω
    IsProbabilityMeasure P[|{ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂}] ∧
      ∫ ω, threeArmCondScore n₀ n₁ n₂ 0 0 (y₁ ω) (y₂ ω) (T ω)
        ∂P[|{ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂}] = (0, 0) := by
  intro y₁ y₂ T
  let A : Set Ω := {ω | 0 < T ω ∧ T ω < n₀ + n₁ + n₂}
  refine ⟨cond_isProbabilityMeasure hPA, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hA]
  have hind : A.indicator (fun ω ↦ threeArmCondScore n₀ n₁ n₂ 0 0 (y₁ ω) (y₂ ω) (T ω)) =
      fun ω ↦ threeArmCondScore n₀ n₁ n₂ 0 0 (y₁ ω) (y₂ ω) (T ω) := by
    ext ω <;> by_cases hω : ω ∈ A <;>
      first
      | simp [Set.indicator_of_mem hω]
      | simp [Set.indicator_of_notMem hω, threeArmCondScore_of_not_mem hω 0 0]
  rw [hind, result1_threeArm_unconditional hN h₀ h₁ h₂ hInt₀ hInt₁ hInt₂ hEq₀ hEq₁ hEq₂]
  simp

/-- **Result 1 for `(MAiNGO, ILS, IMS)` with `(1, 31, 31)` runs**: specialization of the
three-arm conditional score root theorem to the baseline experimental design. -/
theorem result1_threeArm_maingo_ils_ims {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {YMAiNGO : Ω → ℕ} {YILS YIMS : Fin 31 → Ω → ℕ}
    (hMA : ∀ ω, YMAiNGO ω ≤ 1) (hILS : ∀ r ω, YILS r ω ≤ 1) (hIMS : ∀ r ω, YIMS r ω ≤ 1)
    (hMAInt : Integrable (fun ω ↦ (YMAiNGO ω : ℝ)) P)
    (hILSInt : ∀ r, Integrable (fun ω ↦ (YILS r ω : ℝ)) P)
    (hIMSInt : ∀ r, Integrable (fun ω ↦ (YIMS r ω : ℝ)) P)
    (hEqILS : ∀ r, ∫ ω, (YILS r ω : ℝ) ∂P = ∫ ω, (YMAiNGO ω : ℝ) ∂P)
    (hEqIMS : ∀ r, ∫ ω, (YIMS r ω : ℝ) ∂P = ∫ ω, (YMAiNGO ω : ℝ) ∂P)
    (hA : MeasurableSet
      {ω | 0 < YMAiNGO ω + (∑ r : Fin 31, YILS r ω) + (∑ r : Fin 31, YIMS r ω) ∧
        YMAiNGO ω + (∑ r : Fin 31, YILS r ω) + (∑ r : Fin 31, YIMS r ω) < 1 + 31 + 31})
    (hPA : P
      {ω | 0 < YMAiNGO ω + (∑ r : Fin 31, YILS r ω) + (∑ r : Fin 31, YIMS r ω) ∧
        YMAiNGO ω + (∑ r : Fin 31, YILS r ω) + (∑ r : Fin 31, YIMS r ω) < 1 + 31 + 31} ≠ 0) :
    let y₁ := fun ω ↦ ∑ r : Fin 31, YILS r ω
    let y₂ := fun ω ↦ ∑ r : Fin 31, YIMS r ω
    let T := fun ω ↦ YMAiNGO ω + y₁ ω + y₂ ω
    IsProbabilityMeasure P[|{ω | 0 < T ω ∧ T ω < 1 + 31 + 31}] ∧
      ∫ ω, threeArmCondScore 1 31 31 0 0 (y₁ ω) (y₂ ω) (T ω) ∂P = (0, 0) ∧
      ∫ ω, threeArmCondScore 1 31 31 0 0 (y₁ ω) (y₂ ω) (T ω)
        ∂P[|{ω | 0 < T ω ∧ T ω < 1 + 31 + 31}] = (0, 0) := by
  intro y₁ y₂ T
  let Y₀ : Fin 1 → Ω → ℕ := fun _ ↦ YMAiNGO
  have hT_pt (ω : Ω) : (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω = T ω := by simp [Y₀, T]
  have hA' : MeasurableSet
      {ω | 0 < (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω ∧
        (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω < 1 + 31 + 31} := by
    simp_rw [hT_pt]; exact hA
  have hPA' : P
      {ω | 0 < (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω ∧
        (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω < 1 + 31 + 31} ≠ 0 := by
    simp_rw [hT_pt]; exact hPA
  refine ⟨cond_isProbabilityMeasure hPA, ?_, ?_⟩
  · have hu := result1_threeArm_unconditional (n₀ := 1) (n₁ := 31) (n₂ := 31) (by omega)
      (fun _ ↦ hMA) hILS hIMS (fun _ ↦ hMAInt) hILSInt hIMSInt (fun _ ↦ rfl) hEqILS hEqIMS
    change ∫ ω, threeArmCondScore 1 31 31 0 0 (y₁ ω) (y₂ ω)
      ((∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω) ∂P = (0, 0) at hu
    simp_rw [hT_pt] at hu
    exact hu
  · have hc := (result1_threeArm_conditional (n₀ := 1) (n₁ := 31) (n₂ := 31) (by omega)
      (fun _ ↦ hMA) hILS hIMS (fun _ ↦ hMAInt) hILSInt hIMSInt (fun _ ↦ rfl) hEqILS hEqIMS
      hA' hPA').2
    change ∫ ω, threeArmCondScore 1 31 31 0 0 (y₁ ω) (y₂ ω)
      ((∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω)
      ∂P[|{ω | 0 < (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω ∧
        (∑ r : Fin 1, Y₀ r ω) + y₁ ω + y₂ ω < 1 + 31 + 31}] = (0, 0) at hc
    simp_rw [hT_pt] at hc
    exact hc

/-! ### 4. Uniqueness of Population Root `α* = 0` and Asymptotic Consistency of cMLE -/

/-- Population expected conditional logistic score `Ψ(α) = E[condScore m α YBar T]`
(`L1904`--`L1910`). -/
noncomputable def popCondScore {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (P : Measure Ω)
    (YBar T : Ω → ℕ) (α : ℝ) : ℝ :=
  ∫ ω, condScore m α (YBar ω) (T ω) ∂P

/-- Unfolding lemma for `popCondScore`. -/
lemma popCondScore_def {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (P : Measure Ω)
    (YBar T : Ω → ℕ) (α : ℝ) :
    popCondScore m P YBar T α = ∫ ω, condScore m α (YBar ω) (T ω) ∂P :=
  rfl

private lemma integrable_condScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (m : ℕ) (α : ℝ) {YBar T : Ω → ℕ}
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P) :
    Integrable (fun ω ↦ condScore m α (YBar ω) (T ω)) P := by
  have hMeas : AEStronglyMeasurable (fun ω ↦ condScore m α (YBar ω) (T ω)) P :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ condScore m α p.1 p.2)).comp_aemeasurable
      (hBarMeas.prodMk hTMeas) |>.aestronglyMeasurable
  refine (integrable_add_fun hBarInt.norm (integrable_const 1)).mono' hMeas
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases h : 0 < T ω ∧ T ω < m + 1
  · rw [condScore_of_mem h.1 h.2 α]
    have hq0 := (condLogisticProb_pos h.1 h.2 α).le
    have hq1 := (condLogisticProb_lt_one h.1 h.2 α).le
    calc |(YBar ω : ℝ) - condLogisticProb m α (T ω)|
        ≤ |(YBar ω : ℝ)| + |condLogisticProb m α (T ω)| := abs_sub _ _
      _ = ‖(YBar ω : ℝ)‖ + condLogisticProb m α (T ω) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hq0]
      _ ≤ ‖(YBar ω : ℝ)‖ + 1 := add_le_add_right hq1 _
  · rw [condScore_of_not_mem h α, abs_zero]; positivity

/-- `popCondScore m P YBar T` is `(1 / 4)`-Lipschitz on any probability space. -/
theorem lipschitzWith_popCondScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {YBar T : Ω → ℕ}
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P) :
    LipschitzWith (1 / 4 : ℝ≥0) (popCondScore m P YBar T) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α₁ α₂
  have h1 := integrable_condScore m α₁ hBarMeas hTMeas hBarInt
  have h2 := integrable_condScore m α₂ hBarMeas hTMeas hBarInt
  rw [popCondScore_def, popCondScore_def, Real.dist_eq, ← integral_sub h1 h2]
  calc |∫ ω, condScore m α₁ (YBar ω) (T ω) - condScore m α₂ (YBar ω) (T ω) ∂P|
      = ‖∫ ω, condScore m α₁ (YBar ω) (T ω) - condScore m α₂ (YBar ω) (T ω) ∂P‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖condScore m α₁ (YBar ω) (T ω) - condScore m α₂ (YBar ω) (T ω)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, ((1 / 4 : ℝ≥0) : ℝ) * dist α₁ α₂ ∂P := by
        refine integral_mono (h1.sub h2).norm (integrable_const _) fun ω ↦ ?_
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (lipschitzWith_condScore m (YBar ω) (T ω)).dist_le_mul α₁ α₂
    _ = ((1 / 4 : ℝ≥0) : ℝ) * dist α₁ α₂ := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- `popCondScore m P YBar T` is continuous. -/
theorem continuous_popCondScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {YBar T : Ω → ℕ}
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P) :
    Continuous (popCondScore m P YBar T) :=
  (lipschitzWith_popCondScore hBarMeas hTMeas hBarInt).continuous

/-- Whenever informative realizations `0 < T < m + 1` have positive probability,
`popCondScore m P YBar T` is strictly decreasing on `ℝ`. -/
theorem strictAnti_popCondScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {YBar T : Ω → ℕ}
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < m + 1}) :
    StrictAnti (popCondScore m P YBar T) := by
  intro α₁ α₂ hlt
  have h1 := integrable_condScore m α₁ hBarMeas hTMeas hBarInt
  have h2 := integrable_condScore m α₂ hBarMeas hTMeas hBarInt
  let h : Ω → ℝ := fun ω ↦ condScore m α₁ (YBar ω) (T ω) - condScore m α₂ (YBar ω) (T ω)
  have hnn : ∀ ω, 0 ≤ h ω := fun ω ↦ by
    by_cases hω : 0 < T ω ∧ T ω < m + 1
    · exact sub_nonneg.mpr ((strictAnti_condScore hω.1 hω.2).antitone hlt.le)
    · simp [h, condScore_of_not_mem hω]
  have hsub : {ω | 0 < T ω ∧ T ω < m + 1} ⊆ Function.support h := fun ω hω ↦
    ne_of_gt (sub_pos.mpr (strictAnti_condScore hω.1 hω.2 hlt))
  have hAne : P {ω | 0 < T ω ∧ T ω < m + 1} ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hPos
    exact lt_irrefl 0 hPos
  have hint_pos : 0 < ∫ ω, h ω ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all P hnn) (h1.sub h2)).mpr
      (lt_of_lt_of_le (pos_iff_ne_zero.mpr hAne) (measure_mono hsub))
  rw [popCondScore_def, popCondScore_def]
  linarith [integral_sub h1 h2]

/-- Under `popCondScore m P YBar T 0 = 0` and positive informative-dataset probability, `α* = 0`
is the unique root of the population estimating equation (`sec:stats_proof`). -/
theorem popCondScore_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {YBar T : Ω → ℕ}
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < m + 1})
    (hZero : popCondScore m P YBar T 0 = 0) (α : ℝ) :
    popCondScore m P YBar T α = 0 ↔ α = 0 := by
  conv_lhs => rw [← hZero]
  exact (strictAnti_popCondScore hBarMeas hTMeas hBarInt hPos).injective.eq_iff

/-- Compact-interval identifiability of the unique population score root `0` via
`ProbabilityTheory.hasIdentifiableZero_of_compact`. -/
theorem hasIdentifiableZero_popCondScore_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {YBar T : Ω → ℕ} {R : ℝ} (hR : 0 < R)
    (hBarMeas : AEMeasurable YBar P) (hTMeas : AEMeasurable T P)
    (hBarInt : Integrable (fun ω ↦ (YBar ω : ℝ)) P)
    (hPos : 0 < P.real {ω | 0 < T ω ∧ T ω < m + 1})
    (hZero : popCondScore m P YBar T 0 = 0) :
    ProbabilityTheory.HasIdentifiableZero
      (fun α : Set.Icc (-R) R ↦ popCondScore m P YBar T α.1)
      ⟨0, neg_nonpos.mpr hR.le, hR.le⟩ := by
  have _ : CompactSpace (Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ProbabilityTheory.hasIdentifiableZero_of_compact
    ((continuous_popCondScore hBarMeas hTMeas hBarInt).comp continuous_subtype_val) hZero
    fun α hne ↦ ?_
  rw [Ne, popCondScore_eq_zero_iff hBarMeas hTMeas hBarInt hPos hZero]
  exact fun h ↦ hne (Subtype.ext h)

/-- Empirical average conditional logistic score across `n` i.i.d. datasets:
`(1 / n) * ∑ i < n, condScore m α (YBar i ω) (T i ω)`. -/
noncomputable def empCondScore {Ω : Type*} (m : ℕ) (YBar T : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω)
    (α : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, condScore m α (YBar i ω) (T i ω)

/-- Unfolding lemma for `empCondScore`. -/
lemma empCondScore_def {Ω : Type*} (m : ℕ) (YBar T : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (α : ℝ) :
    empCondScore m YBar T n ω α =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, condScore m α (YBar i ω) (T i ω) :=
  rfl

/-- `α ↦ empCondScore m YBar T n ω α` is `(1 / 4)`-Lipschitz uniformly in `(n, ω)`. -/
theorem lipschitzWith_empCondScore {Ω : Type*} (m : ℕ) (YBar T : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    LipschitzWith (1 / 4 : ℝ≥0) (empCondScore m YBar T n ω) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro α₁ α₂
  by_cases hn : n = 0
  · subst hn; simp [empCondScore]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [empCondScore_def, empCondScore_def, Real.dist_eq, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
          (condScore m α₁ (YBar i ω) (T i ω) - condScore m α₂ (YBar i ω) (T i ω))|
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            |condScore m α₁ (YBar i ω) (T i ω) - condScore m α₂ (YBar i ω) (T i ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, ((1 / 4 : ℝ≥0) : ℝ) * dist α₁ α₂ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          rw [← Real.dist_eq]
          exact (lipschitzWith_condScore m (YBar i ω) (T i ω)).dist_le_mul α₁ α₂
      _ = ((1 / 4 : ℝ≥0) : ℝ) * dist α₁ α₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma bddAbove_emp_sub_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : ℕ) (R : ℝ) (YBar T : ℕ → Ω → ℕ)
    (hBar : ∀ i ω, YBar i ω ≤ 1)
    (hBarMeas : AEMeasurable (YBar 0) P) (hTMeas : AEMeasurable (T 0) P)
    (hBarInt : Integrable (fun ω ↦ (YBar 0 ω : ℝ)) P) (n : ℕ) (ω : Ω) :
    BddAbove (Set.range fun α : Set.Icc (-R) R ↦
      |empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨α, rfl⟩
  have hemp : |empCondScore m YBar T n ω α.1| ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; simp [empCondScore]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [empCondScore_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, condScore m α.1 (YBar i ω) (T i ω)|
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |condScore m α.1 (YBar i ω) (T i ω)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ abs_condScore_le_one α.1 (hBar i ω))
              (inv_nonneg.mpr hn_pos.le)
        _ = 1 := by simp [hn_pos.ne']
  have hpop : |popCondScore m P (YBar 0) (T 0) α.1| ≤ 1 := by
    rw [popCondScore_def, ← Real.norm_eq_abs]
    calc ‖∫ ω', condScore m α.1 (YBar 0 ω') (T 0 ω') ∂P‖
        ≤ ∫ ω', ‖condScore m α.1 (YBar 0 ω') (T 0 ω')‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω', (1 : ℝ) ∂P := integral_mono
          (integrable_condScore m α.1 hBarMeas hTMeas hBarInt).norm (integrable_const 1)
          fun ω' ↦ by rw [Real.norm_eq_abs]; exact abs_condScore_le_one α.1 (hBar 0 ω')
      _ = 1 := by simp
  linarith [abs_sub (empCondScore m YBar T n ω α.1) (popCondScore m P (YBar 0) (T 0) α.1)]

/-- **Uniform convergence in probability on `[-R, R]`**: using
`ProbabilityTheory.strong_law_ae_real` on a finite grid covering `[-R, R]` and `(1 / 4)`-Lipschitz
equicontinuity of `condScore`, the supremum error
`⨆ α ∈ [-R, R], |empCondScore n ω α - popCondScore α|` tends to `0` in probability. -/
theorem tendsto_measureReal_sup_empCondScore_sub_popCondScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {R : ℝ} (hR : 0 < R)
    {YBar T : ℕ → Ω → ℕ}
    (hBarMeas : ∀ i, Measurable (YBar i)) (hTMeas : ∀ i, Measurable (T i))
    (hBarInt : Integrable (fun ω ↦ (YBar 0 ω : ℝ)) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (YBar i ω, T i ω)))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (YBar i ω, T i ω)) (fun ω ↦ (YBar 0 ω, T 0 ω)) P P) :
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ P.real {ω | c ≤ ⨆ α : Set.Icc (-R) R,
        |empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1|})
        atTop (𝓝 0) := by
  intro c hc
  obtain ⟨G, _, hG_fin, hG_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Set.Icc (-R) R) (c := fun a ↦ Metric.ball a c)
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hc⟩)
  let Gf : Finset ℝ := hG_fin.toFinset
  have hpoint (g : ℝ) :
      Tendsto (fun n ↦ P.real {ω | c / 4 ≤ |empCondScore m YBar T n ω g -
        popCondScore m P (YBar 0) (T 0) g|}) atTop (𝓝 0) := by
    let f_score : ℕ × ℕ → ℝ := fun p ↦ condScore m g p.1 p.2
    have hf_meas : Measurable f_score := Measurable.of_discrete
    let X : ℕ → Ω → ℝ := fun i ω ↦ f_score (YBar i ω, T i ω)
    have hX_meas (i : ℕ) : Measurable (X i) := hf_meas.comp ((hBarMeas i).prodMk (hTMeas i))
    have hae := ProbabilityTheory.strong_law_ae_real X
      (integrable_condScore m g (hBarMeas 0).aemeasurable (hTMeas 0).aemeasurable hBarInt)
      (fun i j hij ↦ (hindep hij).comp hf_meas hf_meas)
      (fun i ↦ (hident i).comp hf_meas)
    have hae' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empCondScore m YBar T n ω g) atTop
        (𝓝 (popCondScore m P (YBar 0) (T 0) g)) := by
      filter_upwards [hae] with ω hω
      simpa [empCondScore_def, popCondScore_def, div_eq_inv_mul, mul_comm, X, f_score] using hω
    have hemp_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ empCondScore m YBar T n ω g) P := by
      have hm : Measurable (fun ω ↦ empCondScore m YBar T n ω g) :=
        measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
      exact hm.aestronglyMeasurable
    have hmeas := tendstoInMeasure_of_tendsto_ae hemp_meas hae'
    rw [tendstoInMeasure_iff_measureReal_dist] at hmeas
    simpa only [Real.dist_eq] using hmeas (c / 4) (by positivity)
  have hsub (n : ℕ) :
      {ω | c ≤ ⨆ α : Set.Icc (-R) R,
        |empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1|} ⊆
      ⋃ g ∈ Gf, {ω | c / 4 ≤
        |empCondScore m YBar T n ω g - popCondScore m P (YBar 0) (T 0) g|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have : Nonempty (Set.Icc (-R) R) := ⟨⟨0, neg_nonpos.mpr hR.le, hR.le⟩⟩
    have hsup_le :
        (⨆ α : Set.Icc (-R) R,
          |empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1|) ≤
        3 * c / 4 := by
      refine ciSup_le fun α ↦ ?_
      have hcov := hG_cov α.2
      simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨g, hg, hdist⟩
      have hg_lt := hnot g (hG_fin.mem_toFinset.mpr hg)
      have hball : |α.1 - g| < c := by simpa [Real.dist_eq] using Metric.mem_ball.mp hdist
      have h14 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
      have hl_emp := (lipschitzWith_empCondScore m YBar T n ω).dist_le_mul α.1 g
      have hl_pop := (lipschitzWith_popCondScore (m := m) (hBarMeas 0).aemeasurable
        (hTMeas 0).aemeasurable hBarInt).dist_le_mul g α.1
      rw [Real.dist_eq, Real.dist_eq] at hl_emp hl_pop
      rw [abs_sub_comm g α.1] at hl_pop
      have htri1 := abs_sub_le (empCondScore m YBar T n ω α.1)
        (empCondScore m YBar T n ω g) (popCondScore m P (YBar 0) (T 0) α.1)
      have htri2 := abs_sub_le (empCondScore m YBar T n ω g)
        (popCondScore m P (YBar 0) (T 0) g) (popCondScore m P (YBar 0) (T 0) α.1)
      linarith [h14 ▸ hl_emp, h14 ▸ hl_pop]
    exact absurd hω (not_le.mpr (hsup_le.trans_lt (by linarith)))
  have hsum_tend : Tendsto (fun n ↦ ∑ g ∈ Gf, P.real {ω | c / 4 ≤
      |empCondScore m YBar T n ω g - popCondScore m P (YBar 0) (T 0) g|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Gf fun g _ ↦ hpoint g
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  exact (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_biUnion_finset_le Gf _)

/-- **Result 1 (asymptotic consistency of cMLE at `0`, `sec:stats_proof`)**: under i.i.d.
datasets `(YBar_i, T_i)` with `YBar_i ≤ 1`, `YBar_0 ≤ T_0`, `T_0 - YBar_0 ≤ m`, marginal
equality `E[YBar_0] = E[T_0] / (m + 1)` (`eq:constancya`), and positive informative-dataset
probability, any approximate cMLE `αHat n` on `[-R, R]` converges in probability to `0`. -/
theorem result1_cMLE_consistent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {R : ℝ} (hR : 0 < R)
    {YBar T : ℕ → Ω → ℕ} {αHat : ℕ → Ω → Set.Icc (-R) R}
    (hBar : ∀ i ω, YBar i ω ≤ 1) (hTy : ∀ ω, YBar 0 ω ≤ T 0 ω)
    (hTm : ∀ ω, T 0 ω - YBar 0 ω ≤ m)
    (hBarMeas : ∀ i, Measurable (YBar i)) (hTMeas : ∀ i, Measurable (T i))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (YBar i ω, T i ω)))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (YBar i ω, T i ω)) (fun ω ↦ (YBar 0 ω, T 0 ω)) P P)
    (hEq : ∫ ω, (YBar 0 ω : ℝ) ∂P = (∫ ω, (T 0 ω : ℝ) ∂P) / ((m + 1 : ℕ) : ℝ))
    (hPos : 0 < P.real {ω | 0 < T 0 ω ∧ T 0 ω < m + 1})
    (hEst : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω α ↦ empCondScore m YBar T n ω α.1) αHat) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω) ⟨0, neg_nonpos.mpr hR.le, hR.le⟩})
        atTop (𝓝 0) := by
  have hBarInt : Integrable (fun ω ↦ (YBar 0 ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hBarMeas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hBar 0 ω)
  have hTInt : Integrable (fun ω ↦ (T 0 ω : ℝ)) P :=
    (integrable_const ((m + 1 : ℕ) : ℝ)).mono'
      (measurable_from_top.comp (hTMeas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have := hBar 0 ω; have := hTy ω; have := hTm ω
        exact_mod_cast (show T 0 ω ≤ m + 1 by omega))
  have hZero : popCondScore m P (YBar 0) (T 0) 0 = 0 := by
    rw [popCondScore_def, integral_congr_ae (ae_of_all P fun ω ↦
        condScore_zero_eq_sub_div (hBar 0 ω) (hTy ω) (hTm ω)),
      integral_sub hBarInt (hTInt.div_const _), integral_div, hEq, sub_self]
  have hid := hasIdentifiableZero_popCondScore_Icc hR (hBarMeas 0).aemeasurable
    (hTMeas 0).aemeasurable hBarInt hPos hZero
  let U : ℕ → Ω → ℝ := fun n ω ↦ ⨆ α : Set.Icc (-R) R,
    |empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1|
  have hU_bound (n : ℕ) (ω : Ω) (α : Set.Icc (-R) R) :
      ‖empCondScore m YBar T n ω α.1 - popCondScore m P (YBar 0) (T 0) α.1‖ ≤ U n ω := by
    rw [Real.norm_eq_abs]
    exact le_ciSup (bddAbove_emp_sub_pop m R YBar T hBar (hBarMeas 0).aemeasurable
      (hTMeas 0).aemeasurable hBarInt n ω) α
  exact fun _ hε ↦ ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxZEstimator hid hEst
    hU_bound (tendsto_measureReal_sup_empCondScore_sub_popCondScore (m := m) hR hBarMeas hTMeas
      hBarInt hindep hident) hε

/-- **Result 1 (asymptotic consistency of two-arm cMLE under `eq:constancya`)**: given i.i.d.
experiments `(YBar_i, YHat_i)` with `YBar_i ≤ 1`, `YHat_i r ≤ 1`, marginal equality
`E[YHat_0 r] = E[YBar_0]` for all `r : Fin m`, and positive informative-dataset probability, any
approximate cMLE `αHat n` on `[-R, R]` converges in probability to `0`. -/
theorem result1_cMLE_consistent_twoArm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {R : ℝ} (hR : 0 < R)
    {YBar : ℕ → Ω → ℕ} {YHat : ℕ → Fin m → Ω → ℕ} {αHat : ℕ → Ω → Set.Icc (-R) R}
    (hBar : ∀ i ω, YBar i ω ≤ 1) (hHat : ∀ i r ω, YHat i r ω ≤ 1)
    (hBarMeas : ∀ i, Measurable (YBar i)) (hHatMeas : ∀ i r, Measurable (YHat i r))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (YBar i ω, fun r ↦ YHat i r ω)))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (YBar i ω, fun r ↦ YHat i r ω)) (fun ω ↦ (YBar 0 ω, fun r ↦ YHat 0 r ω)) P P)
    (hEq : ∀ r : Fin m, ∫ ω, (YHat 0 r ω : ℝ) ∂P = ∫ ω, (YBar 0 ω : ℝ) ∂P)
    (hPos : 0 < P.real {ω | 0 < YBar 0 ω + ∑ r : Fin m, YHat 0 r ω ∧
      YBar 0 ω + ∑ r : Fin m, YHat 0 r ω < m + 1})
    (hEst : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω α ↦
        empCondScore m YBar (fun i ω ↦ YBar i ω + ∑ r : Fin m, YHat i r ω) n ω α.1) αHat) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω) ⟨0, neg_nonpos.mpr hR.le, hR.le⟩})
        atTop (𝓝 0) := by
  let T : ℕ → Ω → ℕ := fun i ω ↦ YBar i ω + ∑ r : Fin m, YHat i r ω
  let f : ℕ × (Fin m → ℕ) → ℕ × ℕ := fun p ↦ (p.1, p.1 + ∑ r : Fin m, p.2 r)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_fst.add
      (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).comp measurable_snd))
  have hTMeas (i : ℕ) : Measurable (T i) :=
    (hBarMeas i).add (Finset.measurable_sum _ fun r _ ↦ hHatMeas i r)
  have hBarInt : Integrable (fun ω ↦ (YBar 0 ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hBarMeas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hBar 0 ω)
  have hHatInt (r : Fin m) : Integrable (fun ω ↦ (YHat 0 r ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hHatMeas 0 r)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hHat 0 r ω)
  have hEqT : ∫ ω, (YBar 0 ω : ℝ) ∂P = (∫ ω, (T 0 ω : ℝ) ∂P) / ((m + 1 : ℕ) : ℝ) := by
    have hsum_int := integrable_finset_sum_fun Finset.univ fun r _ ↦ hHatInt r
    have hTeq : (fun ω ↦ (T 0 ω : ℝ)) = fun ω ↦ (YBar 0 ω : ℝ) + ∑ r : Fin m, (YHat 0 r ω : ℝ) :=
      funext fun ω ↦ by simp [T, Nat.cast_add, Nat.cast_sum]
    rw [hTeq, integral_add hBarInt hsum_int,
      integral_finset_sum_fun Finset.univ fun r _ ↦ hHatInt r]
    simp_rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hm1]; ring
  exact result1_cMLE_consistent hR hBar (fun _ ↦ Nat.le_add_right _ _)
    (fun ω ↦ by
      rw [show T 0 ω - YBar 0 ω = ∑ r : Fin m, YHat 0 r ω from Nat.add_sub_cancel_left _ _]
      exact (Finset.sum_le_sum fun r _ ↦ hHat 0 r ω).trans (by simp))
    hBarMeas hTMeas (fun i j hij ↦ (hindep hij).comp hf hf) (fun i ↦ (hident i).comp hf)
    hEqT hPos hEst

end Papers.arxiv_2503_03625
