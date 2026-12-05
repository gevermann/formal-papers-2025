/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.LevelAlpha
public import Papers.arxiv_2512_22403.PowerOne
public import Papers.arxiv_2512_22403.SuboptSampling
public import Papers.arxiv_2512_22403.AdaptivityGain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Stopping Time Bounds, Main Theorem, and Adaptivity Gain Bridge

Formalizes the tail-sum expectation identity for `WithTop ℕ`-valued stopping times, the
nonasymptotic expected stopping-time bounds of `arXiv:2512.22403` (`arXiv_v0.tex`, Section IV-B
Theorem 1 part 3 and Section VI-D3), the comparison to the reference threshold `t₀`, the combined
main theorem packaging all three parts of Theorem 1, and the bridge to the passive single-source
upper-bound threshold comparison (Corollary 1, Section VI-E) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22403.lintegral_asn2tStoppingTime_eq_tsum`
- `Papers.arxiv_2512_22403.stopThreshT0`
- `Papers.arxiv_2512_22403.expected_stopping_time_le_thresholds`
- `Papers.arxiv_2512_22403.expected_stopping_time_bound`
- `Papers.arxiv_2512_22403.main_theorem`
- `Papers.arxiv_2512_22403.gain_of_adaptivity_upper_bound`
- `Papers.arxiv_2512_22403.eventually_expected_stopping_time_div_log_le_passive`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Theorem 1 (`\label{thm:main_thm}`), Section VI-D3
  (`\label{a:proof_of_expect_stop_time}`), Corollary 1 (`\label{co:comparison}`), and Section VI-E
  (`\label{a:proof_of_comparison}`).

## Formalization notes

- Theorem 1 part 3 (`\label{thm:main_thm}`) invokes the suboptimal-source bound from Lemma 3 in
  its proof (`\label{a:proof_of_expect_stop_time}`), which requires the `O(√N_{a*,t})` individual
  regret bound on `a*` and the exploration-constant lower bound
  `C ≥ K (c₁ + 40 K) + 4 K √(5 K (c₁ + 20 K))`; these hypotheses are stated explicitly here and
  documented in `README.md#formalization-notes` Item 5.
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Tail-Sum Identity for Stopping Times -/

section TailSum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma enat_toENNReal_eq_tsum_indicator (x : ℕ∞) :
    ENat.toENNReal x = ∑' t : ℕ, if (t : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  cases x with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range n) (fun t ht ↦ by
      simp only [Finset.mem_range, not_lt] at ht; simp [not_lt.mpr ht])]
    calc (n : ℝ≥0∞) = ∑ _t ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
      _ = ∑ t ∈ Finset.range n, if t < n then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]

/-- Tail-sum expectation identity for `asn2tStoppingTime`:
`∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' t : ℕ, P {ω | (t : WithTop ℕ) < τ ω}`. -/
theorem lintegral_asn2tStoppingTime_eq_tsum {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Ω → ℝ} (hW : Adapted ℱ W) (α : ℝ) :
    ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime W α ω) ∂P =
      ∑' t : ℕ, P {ω | (t : WithTop ℕ) < asn2tStoppingTime W α ω} := by
  have hmeas : ∀ t : ℕ,
      Measurable (fun ω ↦ if (t : WithTop ℕ) < asn2tStoppingTime W α ω then (1 : ℝ≥0∞) else 0) :=
    fun t ↦ Measurable.ite (measurableSet_lt_asn2tStoppingTime hW α t) measurable_const
      measurable_const
  calc ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime W α ω) ∂P
      = ∫⁻ ω, ∑' t : ℕ, (if (t : WithTop ℕ) < asn2tStoppingTime W α ω then (1 : ℝ≥0∞) else 0) ∂P :=
        lintegral_congr fun ω ↦ enat_toENNReal_eq_tsum_indicator (asn2tStoppingTime W α ω)
    _ = ∑' t : ℕ, ∫⁻ ω,
          (if (t : WithTop ℕ) < asn2tStoppingTime W α ω then (1 : ℝ≥0∞) else 0) ∂P :=
        lintegral_tsum fun t ↦ (hmeas t).aemeasurable
    _ = ∑' t : ℕ, P {ω | (t : WithTop ℕ) < asn2tStoppingTime W α ω} := by
        refine tsum_congr fun t ↦ ?_
        have hEq : (fun ω ↦ if (t : WithTop ℕ) < asn2tStoppingTime W α ω then (1 : ℝ≥0∞) else 0) =
            Set.indicator {ω | (t : WithTop ℕ) < asn2tStoppingTime W α ω} (1 : Ω → ℝ≥0∞) := by
          ext ω; simp [Set.indicator]
        rw [hEq, lintegral_indicator_one (measurableSet_lt_asn2tStoppingTime hW α t)]

private lemma tsum_ennreal_split_le_of_le_one {f : ℕ → ℝ≥0∞} (hf : ∀ t, f t ≤ 1) (N : ℕ) :
    ∑' t : ℕ, f t ≤ (N : ℝ≥0∞) + ∑' t : ℕ, if N ≤ t then f t else 0 := by
  have hpw : ∀ t : ℕ, f t ≤ (if t < N then (1 : ℝ≥0∞) else 0) + (if N ≤ t then f t else 0) := by
    intro t
    by_cases ht : t < N
    · simp only [ht, ↓reduceIte, not_le.mpr ht, add_zero]; exact hf t
    · simp only [ht, ↓reduceIte, not_lt.mp ht, zero_add, le_rfl]
  calc ∑' t : ℕ, f t
      ≤ ∑' t : ℕ, ((if t < N then (1 : ℝ≥0∞) else 0) + (if N ≤ t then f t else 0)) :=
        tsum_le_tsum hpw
    _ = (∑' t : ℕ, if t < N then (1 : ℝ≥0∞) else 0) + ∑' t : ℕ, if N ≤ t then f t else 0 :=
        tsum_add
    _ = (N : ℝ≥0∞) + ∑' t : ℕ, if N ≤ t then f t else 0 := by
        congr 1
        rw [tsum_eq_sum (s := Finset.range N) (fun t ht ↦ by
          simp only [Finset.mem_range, not_lt] at ht; simp [not_lt.mpr ht])]
        calc ∑ t ∈ Finset.range N, (if t < N then (1 : ℝ≥0∞) else 0)
            = ∑ _t ∈ Finset.range N, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
          _ = (N : ℝ≥0∞) := by simp

private lemma tsum_inv_sq_ite_le {N : ℕ} (hN : 2 ≤ N) :
    ∑' t : ℕ, (if N ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) := by
  have hg : Summable (fun t : ℕ ↦ if N ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hg.tsum_le_of_sum_range_le fun n ↦ ?_
  by_cases hn : N ≤ n
  · let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) - 1)
    have hsplit : ∑ t ∈ Finset.range n, (if N ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) =
        ∑ t ∈ Finset.Ico N n, (1 : ℝ) / (t : ℝ) ^ 2 := by
      rw [← Finset.sum_filter, show (Finset.range n).filter (fun t ↦ N ≤ t) = Finset.Ico N n by
        ext t; simp [and_comm]]
    rw [hsplit]
    have hterm : ∀ t ∈ Finset.Ico N n, (1 : ℝ) / (t : ℝ) ^ 2 ≤ g t - g (t + 1) := fun t ht ↦ by
      have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast hN.trans (Finset.mem_Ico.mp ht).1
      have ht0 : (0 : ℝ) < t := by linarith
      have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
      rw [show g (t + 1) = (1 : ℝ) / (t : ℝ) by dsimp only [g]; push_cast; ring_nf]; dsimp [g]
      have hdiff : 1 / ((t : ℝ) - 1) - 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 =
          1 / (((t : ℝ) - 1) * (t : ℝ) ^ 2) := by field_simp [ht0.ne', ht1.ne']; ring
      linarith [div_nonneg zero_le_one (by positivity : 0 ≤ ((t : ℝ) - 1) * (t : ℝ) ^ 2)]
    have htele : ∑ t ∈ Finset.Ico N n, (g t - g (t + 1)) = g N - g n := by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa only [add_assoc, add_zero, Nat.add_sub_of_le hn] using
        Finset.sum_range_sub' (fun k ↦ g (N + k)) (n - N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hgn : 0 ≤ g n := by
      dsimp only [g]; have : (2 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
      exact div_nonneg zero_le_one (by linarith)
    have hgN : g N ≤ 2 / (N : ℝ) := by
      dsimp only [g]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact (Finset.sum_le_sum hterm).trans (by rw [htele]; linarith)
  · have hzero : ∑ t ∈ Finset.range n, (if N ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp [not_le.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) (le_of_not_ge hn))]
    rw [hzero]; positivity

private lemma summable_ite_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hf : Summable f) (N : ℕ) :
    Summable (fun t : ℕ ↦ if N ≤ t then f t else 0) :=
  Summable.of_nonneg_of_le (fun t ↦ by split_ifs <;> [exact hf0 t; exact le_rfl])
    (fun t ↦ by split_ifs <;> [exact le_rfl; exact hf0 t]) hf

private lemma tsum_ite_le_tsum_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hf : Summable f)
    (N : ℕ) :
    ∑' t : ℕ, (if N ≤ t then f t else 0) ≤ ∑' t : ℕ, f t :=
  (summable_ite_of_nonneg hf0 hf N).tsum_le_tsum
    (fun t ↦ by split_ifs <;> [exact le_rfl; exact hf0 t]) hf

private lemma tsum_ite_mono_le {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hf : Summable f)
    {M N : ℕ} (hMN : M ≤ N) :
    ∑' t : ℕ, (if N ≤ t then f t else 0) ≤ ∑' t : ℕ, (if M ≤ t then f t else 0) :=
  (summable_ite_of_nonneg hf0 hf N).tsum_le_tsum
    (fun t ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hMN.trans h1) h2
      · exact hf0 t
      · exact le_rfl)
    (summable_ite_of_nonneg hf0 hf M)

end TailSum

/-! ### Reference Stopping Threshold `t₀` -/

section ReferenceThreshold

/-- Reference stopping threshold `t₀` from the stopping-time order bound:
`inf {m ≥ 1 : ∀ t ≥ m, r_t + σ √(log(t/α)/t) + log(t/α)/t ≤ D}`. -/
noncomputable def stopThreshT0 (D σ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ t : ℕ, m ≤ t →
    rSeq t + σ * Real.sqrt (Real.log ((t : ℝ) / α) / t) + Real.log ((t : ℝ) / α) / t ≤ D}

lemma stopThreshT0_def (D σ α : ℝ) (rSeq : ℕ → ℝ) :
    stopThreshT0 D σ α rSeq = sInf {m : ℕ | 1 ≤ m ∧ ∀ t : ℕ, m ≤ t →
      rSeq t + σ * Real.sqrt (Real.log ((t : ℝ) / α) / t) + Real.log ((t : ℝ) / α) / t ≤ D} := by
  rfl

private lemma tendsto_log_div_nat_zero' {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℕ ↦ Real.log ((t : ℝ) / α) / (t : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have h2 : Tendsto (fun t : ℕ ↦ Real.log α / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log α)
  refine (by simpa only [sub_zero] using h1.sub h2 :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ) - Real.log α / (t : ℝ)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_div ht0 hα.ne', sub_div]

/-- Nonemptiness of the threshold set defining `stopThreshT0` whenever `0 < D`, `0 < α`, and
`rSeq → 0`. -/
lemma exists_mem_stopThreshT0 {D : ℝ} (hD : 0 < D) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    {rSeq : ℕ → ℝ} (hr : Tendsto rSeq atTop (𝓝 0)) :
    {m : ℕ | 1 ≤ m ∧ ∀ t : ℕ, m ≤ t →
      rSeq t + σ * Real.sqrt (Real.log ((t : ℝ) / α) / t) +
        Real.log ((t : ℝ) / α) / t ≤ D}.Nonempty := by
  have hlu := tendsto_log_div_nat_zero' hα
  have hsq : Tendsto (fun t : ℕ ↦ σ * Real.sqrt (Real.log ((t : ℝ) / α) / t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hlu).const_mul σ
  have htot : Tendsto (fun t : ℕ ↦ rSeq t + σ * Real.sqrt (Real.log ((t : ℝ) / α) / t) +
      Real.log ((t : ℝ) / α) / t) atTop (𝓝 0) := by
    simpa only [add_zero] using (hr.add hsq).add hlu
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htot.eventually (ge_mem_nhds hD))
  exact ⟨max 1 m, le_max_left _ _, fun t ht ↦ hm t ((le_max_right _ _).trans ht)⟩

end ReferenceThreshold

/-! ### Nonasymptotic Expected Stopping-Time Bounds -/

section ExpectedStoppingTimeBounds

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}
  {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
  {aStar : Fin K} {gStar : 𝒳 → ℝ} {rSeq : ℕ → ℝ} {C : ℝ}

/-- Exact nonasymptotic expected stopping-time bound in terms of the active failure thresholds
`max (max (activeStopThreshMax ...) (stopThreshT4 α)) 68`, the exploration threshold
`exploreCostT3`, and the tail sums of `E_tᶜ`, `E_{t,a*}ᶜ`, `G_{t,1}ᶜ`, and `G_{t,2}ᶜ`. -/
theorem expected_stopping_time_le_thresholds [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ} (hM : 0 < M)
    (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hr_tend : Tendsto rSeq atTop (𝓝 0))
    (hr_sum : Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ)) :
    let D := discrepancy P₁ P₂ 𝒢 aStar
    let σ := supStd P₁ P₂ 𝒢 aStar
    let tildeσ := supSecMomStd P₁ P₂ 𝒢 aStar
    let T := max (max (activeStopThreshMax K D σ tildeσ α rSeq) (stopThreshT4 α)) 68
    let T₃ := exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C
    let N := max T T₃
    ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
        (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P ≤
      ENNReal.ofReal ((N : ℝ) +
        3 * ∑' t : ℕ, (if N ≤ t then P.real (suboptBoundedEvent δ aStar t)ᶜ else 0) +
        3 * ∑' t : ℕ, (if N ≤ t then P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ
          else 0) +
        3 * ∑' t : ℕ, (if N ≤ t then P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ
          else 0) +
        ∑' t : ℕ, (if N ≤ t then P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ else 0)) ∧
    ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
        (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P ≤
      ENNReal.ofReal ((T : ℝ) + (T₃ : ℝ) +
        3 * ∑' t : ℕ, P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ + 4) := by
  intro D σ tildeσ T T₃ N
  let W := wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂
  let τ := asn2tStoppingTime W α
  have hW_ad : Adapted ℱ W :=
    (stronglyAdapted_wealthProcess hSrc hpred (isBetStrategy_onsBetPred hSrc hpred)).adapted
  rw [lintegral_asn2tStoppingTime_eq_tsum hW_ad α]
  have hN68 : 68 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hsum_E : Summable (fun t : ℕ ↦ P.real (suboptBoundedEvent δ aStar t)ᶜ) :=
    summable_suboptBoundedEvent_compl hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hr hM hReg hc₁ hC
  have hG1_le : ∀ t : ℕ, 1 ≤ t → P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ ≤
      1 / (t : ℝ) ^ 2 := fun t ht ↦
    measureReal_goodMeanEvent_compl_le hSrc hP₁ hP₂ h𝒢 hgStar ht
  have hG2_le : ∀ t : ℕ, 1 ≤ t → P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ ≤
      1 / (t : ℝ) ^ 2 := fun t ht ↦
    measureReal_goodSqEvent_compl_le hSrc hP₁ hP₂ h𝒢 hpred aStar ht
  have hsum_G1 : Summable (fun t : ℕ ↦ P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ) := by
    rw [← summable_nat_add_iff 2]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hG1_le (n + 2) (by omega))
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_left_injective 2))
  have hsum_G2 : Summable (fun t : ℕ ↦ P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ) := by
    rw [← summable_nat_add_iff 2]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hG2_le (n + 2) (by omega))
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_left_injective 2))
  let fE : ℕ → ℝ := fun t ↦ if N ≤ t then P.real (suboptBoundedEvent δ aStar t)ᶜ else 0
  let fEr : ℕ → ℝ := fun t ↦
    if N ≤ t then P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ else 0
  let fG1 : ℕ → ℝ := fun t ↦
    if N ≤ t then P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ else 0
  let fG2 : ℕ → ℝ := fun t ↦
    if N ≤ t then P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ else 0
  have hfE_sum : Summable fE := summable_ite_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_E N
  have hfEr_sum : Summable fEr := summable_ite_of_nonneg (fun _ ↦ measureReal_nonneg) hr_sum N
  have hfG1_sum : Summable fG1 := summable_ite_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_G1 N
  have hfG2_sum : Summable fG2 := summable_ite_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_G2 N
  have htail_pw : ∀ t : ℕ, (if N ≤ t then P {ω | (t : WithTop ℕ) < τ ω} else 0) ≤
      ENNReal.ofReal (3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t) := by
    intro t
    by_cases htN : N ≤ t
    · simp only [htN, ↓reduceIte, fE, fEr, fG1, fG2]
      rw [← MeasureTheory.ofReal_measureReal (s := {ω | (t : WithTop ℕ) < τ ω})]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht68 : 68 ≤ t := hN68.trans htN
      have htT : T ≤ t := (le_max_left _ _).trans htN
      have hact : activeStopThreshMax K D σ tildeσ α rSeq ≤ t :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans htT
      have ht4 : stopThreshT4 α ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htT
      have hsub_W : {ω | (t : WithTop ℕ) < τ ω} ⊆ {ω | W t ω < 1 / α} :=
        fun ω hω ↦ wealth_lt_of_lt_asn2tStoppingTime W α (by omega) hω
      have hsub_D := hsub_W.trans (onsWealth_lt_subset_events h𝒢 δ hpred X₁ X₂ hα hα1 (by omega))
      have hunion12 := measureReal_union_le (μ := P)
        (wealthSmallQuadEvent (selectedDiff δ pred X₁ X₂) α t)
        (wealthSmallLinearEvent (selectedDiff δ pred X₁ X₂) α t)
      have hD_sum : P.real {ω | (t : WithTop ℕ) < τ ω} ≤
          P.real (wealthSmallQuadEvent (selectedDiff δ pred X₁ X₂) α t) +
          P.real (wealthSmallLinearEvent (selectedDiff δ pred X₁ X₂) α t) +
          P.real (wealthNegSumEvent (selectedDiff δ pred X₁ X₂) t) :=
        (measureReal_mono hsub_D).trans ((measureReal_union_le _ _).trans (by linarith))
      have hD1 := measureReal_wealthSmallQuadEvent_le (P := P) (δ := δ) (X₁ := X₁) (X₂ := X₂)
        hP₁ hP₂ h𝒢 hSym hpred hgStar hD hα hα1 hr_tend
        (max_le ((le_max_left _ _).trans (by rw [← activeStopThreshMax_def]; exact hact)) ht4)
      have hD2 := measureReal_wealthSmallLinearEvent_le (P := P) (δ := δ) (X₁ := X₁) (X₂ := X₂)
        hP₁ hP₂ h𝒢 hSym hpred hgStar hD hα hr_tend
        (max_le ht68 (((le_max_left _ _).trans (le_max_right _ _)).trans
          (by rw [← activeStopThreshMax_def]; exact hact)))
      have hD3 := measureReal_wealthNegSumEvent_le (P := P) (δ := δ) (X₁ := X₁) (X₂ := X₂)
        hP₁ hP₂ h𝒢 hSym hpred hgStar hD hr_tend
        (max_le ht68 (((le_max_right _ _).trans (le_max_right _ _)).trans
          (by rw [← activeStopThreshMax_def]; exact hact)))
      linarith
    · simp [htN, fE, fEr, fG1, fG2]
  have hsum_comb : Summable (fun t : ℕ ↦ 3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t) :=
    (((hfE_sum.mul_left 3).add (hfEr_sum.mul_left 3)).add (hfG1_sum.mul_left 3)).add hfG2_sum
  have hnn_comb : ∀ t : ℕ, 0 ≤ 3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t := fun t ↦ by
    have h1 : 0 ≤ fE t := by dsimp [fE]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have h2 : 0 ≤ fEr t := by dsimp [fEr]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have h3 : 0 ≤ fG1 t := by dsimp [fG1]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have h4 : 0 ≤ fG2 t := by dsimp [fG2]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    linarith
  have htsum_eq : ∑' t : ℕ, (3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t) =
      3 * (∑' t : ℕ, fE t) + 3 * (∑' t : ℕ, fEr t) + 3 * (∑' t : ℕ, fG1 t) + ∑' t : ℕ, fG2 t := by
    rw [Summable.tsum_add (((hfE_sum.mul_left 3).add (hfEr_sum.mul_left 3)).add
        (hfG1_sum.mul_left 3)) hfG2_sum,
      Summable.tsum_add ((hfE_sum.mul_left 3).add (hfEr_sum.mul_left 3)) (hfG1_sum.mul_left 3),
      Summable.tsum_add (hfE_sum.mul_left 3) (hfEr_sum.mul_left 3),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hfirst : ∑' t : ℕ, P {ω | (t : WithTop ℕ) < τ ω} ≤
      ENNReal.ofReal ((N : ℝ) + 3 * (∑' t : ℕ, fE t) + 3 * (∑' t : ℕ, fEr t) +
        3 * (∑' t : ℕ, fG1 t) + ∑' t : ℕ, fG2 t) := by
    calc ∑' t : ℕ, P {ω | (t : WithTop ℕ) < τ ω}
        ≤ (N : ℝ≥0∞) + ∑' t : ℕ, (if N ≤ t then P {ω | (t : WithTop ℕ) < τ ω} else 0) :=
          tsum_ennreal_split_le_of_le_one (fun _ ↦ prob_le_one) N
      _ ≤ (N : ℝ≥0∞) + ∑' t : ℕ, ENNReal.ofReal (3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t) :=
          add_le_add_right (tsum_le_tsum htail_pw) _
      _ = ENNReal.ofReal (N : ℝ) +
            ENNReal.ofReal (∑' t : ℕ, (3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t)) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_tsum_of_nonneg hnn_comb hsum_comb]
      _ = ENNReal.ofReal ((N : ℝ) +
            ∑' t : ℕ, (3 * fE t + 3 * fEr t + 3 * fG1 t + fG2 t)) :=
          (ENNReal.ofReal_add (Nat.cast_nonneg N) (tsum_nonneg hnn_comb)).symm
      _ = _ := by rw [htsum_eq]; ring_nf
  refine ⟨hfirst, hfirst.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hN_le : (N : ℝ) ≤ (T : ℝ) + (T₃ : ℝ) := by
    exact_mod_cast (max_le (Nat.le_add_right T T₃) (Nat.le_add_left T₃ T) : N ≤ T + T₃)
  have hE_le : ∑' t : ℕ, fE t ≤ 1 :=
    (tsum_ite_mono_le (fun _ ↦ measureReal_nonneg) hsum_E (le_max_right T T₃)).trans
      (tsum_suboptBoundedEvent_compl_le hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hr hM hReg hc₁ hC)
  have hEr_le : ∑' t : ℕ, fEr t ≤
      ∑' t : ℕ, P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ :=
    tsum_ite_le_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hr_sum N
  have hinv_sum : Summable (fun t : ℕ ↦ if N ≤ t then (1 : ℝ) / (t : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hG1_sum_le : ∑' t : ℕ, fG1 t ≤ 2 / (N : ℝ) :=
    (hfG1_sum.tsum_le_tsum (fun t ↦ by
      dsimp [fG1]; split_ifs with ht
      · exact hG1_le t (by omega)
      · exact le_rfl) hinv_sum).trans (tsum_inv_sq_ite_le (by omega))
  have hG2_sum_le : ∑' t : ℕ, fG2 t ≤ 2 / (N : ℝ) :=
    (hfG2_sum.tsum_le_tsum (fun t ↦ by
      dsimp [fG2]; split_ifs with ht
      · exact hG2_le t (by omega)
      · exact le_rfl) hinv_sum).trans (tsum_inv_sq_ite_le (by omega))
  have h2N : 2 / (N : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < N)) (by norm_num)]
    have : (68 : ℝ) ≤ N := by exact_mod_cast hN68
    linarith
  linarith

/-! ### Relating Active Failure Thresholds to `stopThreshT0` -/

private lemma supStd_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    supStd P₁ P₂ 𝒢 k ≤ 1 := by
  rw [supStd_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨g, hg, rfl⟩
  exact (pairVar_le_pairSecondMoment hP₁ hP₂ h𝒢 hg k).trans
    (pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg k)

private lemma suboptGap_le_discrepancy' (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hK : 2 ≤ K) (aStar : Fin K) :
    suboptGap P₁ P₂ 𝒢 aStar ≤ discrepancy P₁ P₂ 𝒢 aStar := by
  rw [suboptGap_eq_sub_sup' hK aStar]
  have hne : (Finset.univ.erase aStar).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := hne
  have hk_nn := discrepancy_nonneg_of_symmetric hP₁ hP₂ h𝒢 hSym k
  linarith [Finset.le_sup' (discrepancy P₁ P₂ 𝒢) hk]

private lemma exploreCostT3_ge_const_div_pow4 {r c₁ C M : ℝ} (hK : 2 ≤ K) (hr : 0 < r)
    (hc₁ : 2560 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    576 * (2560 * (K : ℝ) / r ^ 2) ^ 2 ≤ (exploreCostT3 K M r c₁ C : ℝ) := by
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  have hC_ge_Kc₁ : (K : ℝ) * c₁ ≤ C := by
    have hsq : 0 ≤ 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) := by positivity
    nlinarith
  have hC160 : 160 ≤ C := by
    have hsq : 0 ≤ 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) := by positivity
    nlinarith
  have hC_ge : 2560 * (K : ℝ) / r ^ 2 ≤ C := by
    have h1 := mul_le_mul_of_nonneg_left hc₁ hK_nn
    rw [show (K : ℝ) * (2560 / r ^ 2) = 2560 * (K : ℝ) / r ^ 2 by ring] at h1
    linarith
  have hlogC : 1 ≤ Real.log (24 * C) := by
    have hexp : Real.exp 1 < 24 * C := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp] at this; exact this.le
  have hT3_geC : 576 * C ^ 2 * (Real.log (24 * C)) ^ 2 ≤ (exploreCostT3 K M r c₁ C : ℝ) := by
    rw [exploreCostT3_def]; exact (le_max_right _ _).trans (Nat.le_ceil _)
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2560 * (K : ℝ) / r ^ 2) hC_ge 2
  nlinarith [show (1 : ℝ) ≤ (Real.log (24 * C)) ^ 2 by nlinarith]

private lemma log_div_le_of_ge_exploreCostT3 {D r c₁ C M : ℝ} {t : ℕ}
    (hK : 2 ≤ K) (hD : 0 < D) (hD1 : D ≤ 1) (hr : 0 < r) (hrD : r ≤ D)
    (hc₁ : 2560 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (htT3 : exploreCostT3 K M r c₁ C ≤ t) :
    61440 * (K : ℝ) / r ^ 2 ≤ Real.sqrt t ∧
      Real.log (t : ℝ) / (t : ℝ) ≤ D ^ 2 / 50000 ∧
      Real.log (t : ℝ) / (t : ℝ) ≤ D / 50000 ∧
      Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) ≤ D / 220 := by
  have hT3_big := exploreCostT3_ge_const_div_pow4 (K := K) (M := M) hK hr hc₁ hC
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity)
    (hT3_big.trans (by exact_mod_cast htT3))
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_t_ge : 61440 * (K : ℝ) / r ^ 2 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 61440 * (K : ℝ) / r ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (61440 * (K : ℝ) / r ^ 2) ^ 2 = 576 * (2560 * (K : ℝ) / r ^ 2) ^ 2 := by ring
    rw [h1]; exact hT3_big.trans (by exact_mod_cast htT3)
  have hsqrt_t_D2 : 100000 / D ^ 2 ≤ Real.sqrt t := by
    have h1 : 100000 / D ^ 2 ≤ 61440 * (K : ℝ) / r ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos hr)]
      have hr2 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hr.le hrD 2
      nlinarith
    linarith
  have hlogt_div_le : Real.log (t : ℝ) / (t : ℝ) ≤ D ^ 2 / 50000 := by
    have hlog_sq : Real.log (t : ℝ) ≤ 2 * Real.sqrt t := by
      have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hsqt_pos
      have h2 : Real.log (t : ℝ) = 2 * Real.log (Real.sqrt t) := by
        conv_lhs => rw [← Real.sq_sqrt ht_pos.le]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hdiv1 : Real.log (t : ℝ) / (t : ℝ) ≤ 2 / Real.sqrt t := by
      rw [div_le_div_iff₀ ht_pos hsqt_pos]; nlinarith [Real.mul_self_sqrt ht_pos.le]
    have hdiv2 : 2 / Real.sqrt t ≤ D ^ 2 / 50000 := by
      rw [div_le_div_iff₀ hsqt_pos (by norm_num)]
      linarith [(div_le_iff₀ (sq_pos_of_pos hD)).mp hsqrt_t_D2]
    linarith
  have hlogt_div_D : Real.log (t : ℝ) / (t : ℝ) ≤ D / 50000 := by
    have : D ^ 2 ≤ D := by nlinarith
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 50000)]
  have hsq_logt : Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) ≤ D / 220 := by
    refine (Real.sqrt_le_sqrt (hlogt_div_le.trans ?_)).trans_eq (Real.sqrt_sq (by positivity))
    rw [div_pow]; norm_num
    exact div_le_div_of_nonneg_left (sq_nonneg D) (by norm_num) (by norm_num)
  exact ⟨hsqrt_t_ge, hlogt_div_le, hlogt_div_D, hsq_logt⟩

private lemma div_sqrt_le_of_ge_exploreCostT3 {D r c₁ C M : ℝ} {t : ℕ}
    (hK : 2 ≤ K) (hD : 0 < D) (hr : 0 < r) (hrD : r ≤ D) (hM : 0 < M)
    (hc₁ : 2560 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (htT3 : exploreCostT3 K M r c₁ C ≤ t) :
    M / Real.sqrt t ≤ D / 4 := by
  have hT3_big := exploreCostT3_ge_const_div_pow4 (K := K) (M := M) hK hr hc₁ hC
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity)
    (hT3_big.trans (by exact_mod_cast htT3))
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have h48 : 48 * (M / r) ≤ Real.sqrt t := by
    rcases le_or_gt (M / r) c₁ with hle | hgt
    · have hsq_nn : 0 ≤ 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) := by
        positivity
      have hC_ge_Kc₁ : (K : ℝ) * c₁ ≤ C := by nlinarith
      have hC160 : 160 ≤ C := by nlinarith
      have hlogC : 1 ≤ Real.log (24 * C) := by
        have hexp : Real.exp 1 < 24 * C := by linarith [Real.exp_one_lt_d9]
        have := Real.log_lt_log (Real.exp_pos 1) hexp
        rw [Real.log_exp] at this; exact this.le
      have hT3_geC : 576 * C ^ 2 * (Real.log (24 * C)) ^ 2 ≤ (t : ℝ) := by
        have h1 : 576 * C ^ 2 * (Real.log (24 * C)) ^ 2 ≤ (exploreCostT3 K M r c₁ C : ℝ) := by
          rw [exploreCostT3_def]; exact (le_max_right _ _).trans (Nat.le_ceil _)
        exact h1.trans (by exact_mod_cast htT3)
      have h24C : 24 * C ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 24 * C)]
        exact Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ (Real.log (24 * C)) ^ 2 by nlinarith])
      nlinarith
    · have hT3_geT2 : 16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2 ≤ (t : ℝ) := by
        have h1 : 16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2 ≤
            (exploreCostT3 K M r c₁ C : ℝ) := by
          rw [exploreCostT3_def]
          exact ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
        exact h1.trans (by exact_mod_cast htT3)
      have hT21_le : optDevThresholdT21 M r c₁ ≤ empiricalMeanThresholdT2 K M r c₁ C := by
        rw [empiricalMeanThresholdT2_def]; exact le_max_right _ _
      have hT21_pos : 0 < optDevThresholdT21 M r c₁ := by
        rw [optDevThresholdT21_def]; exact Real.exp_pos _
      have h4exp : 4 * Real.exp (16 * M ^ 2 / (r ^ 2 * c₁)) ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.exp (16 * M ^ 2 / (r ^ 2 * c₁)))]
        refine Real.sqrt_le_sqrt ?_
        have hsq : (4 * optDevThresholdT21 M r c₁) ^ 2 ≤
            16 * (empiricalMeanThresholdT2 K M r c₁ C + 2) ^ 2 := by nlinarith
        rw [optDevThresholdT21_def] at hsq
        exact hsq.trans hT3_geT2
      have hratio : M / r ≤ M ^ 2 / (r ^ 2 * c₁) := by
        have h1 : (M / r) * c₁ ≤ (M / r) * (M / r) :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
        rw [le_div_iff₀ (by positivity)]
        have h2 : M / r * (r ^ 2 * c₁) = r ^ 2 * ((M / r) * c₁) := by ring
        have h3 : r ^ 2 * ((M / r) * (M / r)) = M ^ 2 := by field_simp [hr.ne']
        nlinarith [sq_pos_of_pos hr]
      have hexp_ge : 16 * (M / r) ≤ Real.exp (16 * M ^ 2 / (r ^ 2 * c₁)) := by
        have h1 := Real.add_one_le_exp (16 * M ^ 2 / (r ^ 2 * c₁))
        have h2 : 16 * (M / r) ≤ 16 * M ^ 2 / (r ^ 2 * c₁) := by
          rw [show 16 * M ^ 2 / (r ^ 2 * c₁) = 16 * (M ^ 2 / (r ^ 2 * c₁)) by ring]
          linarith
        linarith
      nlinarith
  rw [div_le_div_iff₀ hsqt_pos (by norm_num)]
  have h1 : 48 * M ≤ r * Real.sqrt t := by
    have := mul_le_mul_of_nonneg_left h48 hr.le
    rw [show r * (48 * (M / r)) = 48 * M by field_simp [hr.ne']] at this
    exact this
  nlinarith

private lemma activeThresholds_le_max_t0_T3 {D r σ tildeσ α c₁ C M : ℝ}
    (hK : 2 ≤ K) (hD : 0 < D) (hD1 : D ≤ 1) (hr : 0 < r) (hrD : r ≤ D) (hM : 0 < M)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (htilde : tildeσ ≤ σ + D)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hc₁ : 2560 / r ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C) :
    let rTilde : ℕ → ℝ := fun t ↦ if t = 0 then 0 else M / Real.sqrt t
    max (max (activeStopThreshMax K D σ tildeσ α rTilde) (stopThreshT4 α)) 68 ≤
      max (1600000 * stopThreshT0 D σ α (fun _ ↦ 0)) (exploreCostT3 K M r c₁ C) := by
  intro rTilde
  let m : ℕ := stopThreshT0 D σ α (fun _ ↦ 0)
  let T₃ : ℕ := exploreCostT3 K M r c₁ C
  let N : ℕ := max (1600000 * m) T₃
  have hm_mem := Nat.sInf_mem (exists_mem_stopThreshT0 hD σ hα tendsto_const_nhds)
  have hm1 : 1 ≤ m := hm_mem.1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN68 : 68 ≤ N := by
    have : 1600000 ≤ 1600000 * m := Nat.le_mul_of_pos_right 1600000 (by omega)
    exact (by omega : 68 ≤ 1600000).trans (this.trans (le_max_left _ _))
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hlogm_nn : 0 ≤ Real.log ((m : ℝ) / α) :=
    Real.log_nonneg ((one_le_div hα).mpr (by linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]))
  have hm_bound := hm_mem.2 m le_rfl
  have hm_log_le : Real.log ((m : ℝ) / α) / (m : ℝ) ≤ D := by
    have h2 : 0 ≤ σ * Real.sqrt (Real.log ((m : ℝ) / α) / (m : ℝ)) := by positivity
    linarith
  have hm_sig_le : σ * Real.sqrt (Real.log ((m : ℝ) / α) / (m : ℝ)) ≤ D := by
    have h2 : 0 ≤ Real.log ((m : ℝ) / α) / (m : ℝ) := div_nonneg hlogm_nn hm_pos.le
    linarith
  have hstep : ∀ t : ℕ, N ≤ t →
      392 * Real.log ((t : ℝ) / α) ≤ (t : ℝ) ∧
      rhsT1 K σ tildeσ α rTilde t ≤ D / 2 ∧
      rhsT2 K σ α rTilde t ≤ D / 2 ∧
      rhsT3 K σ rTilde t ≤ D / 2 := by
    intro t htN
    have ht1600 : 1600000 * m ≤ t := (le_max_left _ _).trans htN
    have htT3 : T₃ ≤ t := (le_max_right _ _).trans htN
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    obtain ⟨hsqrt_t_ge, _, hlogt_div_D, hsq_logt⟩ :=
      log_div_le_of_ge_exploreCostT3 (K := K) (M := M) hK hD hD1 hr hrD hc₁ hC htT3
    have hlog_inv_le : Real.log (1 / α) ≤ Real.log ((m : ℝ) / α) :=
      Real.log_le_log (one_div_pos.mpr hα)
        (div_le_div_of_nonneg_right (by exact_mod_cast hm1) hα.le)
    have hlog_inv_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα hα1)
    have ht_ge_1600m : 1600000 * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1600
    have hlog_inv_div : Real.log (1 / α) / (t : ℝ) ≤ D / 400000 := by
      have h1 : Real.log (1 / α) / (t : ℝ) ≤ Real.log ((m : ℝ) / α) / (1600000 * (m : ℝ)) :=
        (div_le_div_of_nonneg_left hlog_inv_nn (by positivity) ht_ge_1600m).trans
          (div_le_div_of_nonneg_right hlog_inv_le (by positivity))
      rw [show Real.log ((m : ℝ) / α) / (1600000 * (m : ℝ)) =
        (Real.log ((m : ℝ) / α) / (m : ℝ)) / 1600000 by ring] at h1
      linarith
    have hsig_inv : σ * Real.sqrt (Real.log (1 / α) / (t : ℝ)) ≤ D / 1200 := by
      have h1 : Real.sqrt (Real.log (1 / α) / (t : ℝ)) ≤
          Real.sqrt (Real.log ((m : ℝ) / α) / (m : ℝ)) / 1200 := by
        have hle : Real.log (1 / α) / (t : ℝ) ≤ Real.log ((m : ℝ) / α) / (m : ℝ) / 1440000 := by
          have h1600 : Real.log (1 / α) / (t : ℝ) ≤
              Real.log ((m : ℝ) / α) / (1600000 * (m : ℝ)) :=
            (div_le_div_of_nonneg_left hlog_inv_nn (by positivity) ht_ge_1600m).trans
              (div_le_div_of_nonneg_right hlog_inv_le (by positivity))
          rw [show Real.log ((m : ℝ) / α) / (1600000 * (m : ℝ)) =
            (Real.log ((m : ℝ) / α) / (m : ℝ)) / 1600000 by ring] at h1600
          exact h1600.trans (div_le_div_of_nonneg_left (div_nonneg hlogm_nn hm_pos.le)
            (by norm_num) (by norm_num))
        exact (Real.sqrt_le_sqrt hle).trans_eq (by
          rw [Real.sqrt_div (div_nonneg hlogm_nn hm_pos.le),
            show Real.sqrt 1440000 = 1200 by
              rw [show (1440000 : ℝ) = 1200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
      have hmul := mul_le_mul_of_nonneg_left h1 hσ0
      rw [← mul_div_assoc] at hmul; linarith
    set u : ℝ := Real.log ((t : ℝ) / α) / (t : ℝ)
    have hu_eq : u = Real.log (t : ℝ) / (t : ℝ) + Real.log (1 / α) / (t : ℝ) := by
      dsimp only [u]; rw [div_eq_mul_one_div (t : ℝ) α, Real.log_mul ht_pos.ne'
        (one_div_pos.mpr hα).ne', add_div]
    have hu_nn : 0 ≤ u := by
      rw [hu_eq]
      exact add_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t)))
        ht_pos.le) (div_nonneg hlog_inv_nn ht_pos.le)
    have hu_le : u ≤ D / 40000 := by rw [hu_eq]; linarith
    have hsqrt_u_split : Real.sqrt u ≤
        Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) + Real.sqrt (Real.log (1 / α) / (t : ℝ)) := by
      rw [hu_eq]
      have ha : 0 ≤ Real.log (t : ℝ) / (t : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))) ht_pos.le
      have hb : 0 ≤ Real.log (1 / α) / (t : ℝ) := div_nonneg hlog_inv_nn ht_pos.le
      refine (Real.sqrt_le_sqrt ?_).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      linarith [mul_nonneg (Real.sqrt_nonneg (Real.log (t : ℝ) / (t : ℝ)))
        (Real.sqrt_nonneg (Real.log (1 / α) / (t : ℝ)))]
    have hsig_sq_u : σ * Real.sqrt u ≤ D / 180 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_u_split hσ0
      rw [mul_add] at h1
      have h2 : σ * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) ≤ D / 220 := by
        nlinarith [Real.sqrt_nonneg (Real.log (t : ℝ) / (t : ℝ))]
      linarith
    have hK_sqrt : ((K : ℝ) - 1) / Real.sqrt t ≤ D / 61440 := by
      have h1 : ((K : ℝ) - 1) / Real.sqrt t ≤ (K : ℝ) / (61440 * (K : ℝ) / r ^ 2) :=
        (div_le_div_of_nonneg_right (by linarith) hsqt_pos.le).trans
          (div_le_div_of_nonneg_left (by linarith) (by positivity) hsqrt_t_ge)
      have h2 : (K : ℝ) / (61440 * (K : ℝ) / r ^ 2) = r ^ 2 / 61440 := by
        field_simp [(by linarith : (K : ℝ) ≠ 0)]
      have h3 : r ^ 2 ≤ D := by nlinarith only [hr, hrD, hD1]
      rw [h2] at h1; linarith
    have h2K_sqrt : 2 * ((K : ℝ) - 1) / Real.sqrt t ≤ D / 30720 := by
      rw [mul_div_assoc]; linarith only [hK_sqrt]
    have hr_t_le : rTilde t ≤ D / 4 := by
      have ht0 : t ≠ 0 := by omega
      simp only [rTilde, ht0, ↓reduceIte]
      exact div_sqrt_le_of_ge_exploreCostT3 hK hD hr hrD hM hc₁ hC htT3
    have h4log : Real.sqrt (4 * Real.log (t : ℝ) / (t : ℝ)) ≤ D / 110 := by
      rw [show 4 * Real.log (t : ℝ) / (t : ℝ) = 4 * (Real.log (t : ℝ) / (t : ℝ)) by ring,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith only [hsq_logt]
    have hσ_4log : σ * Real.sqrt (4 * Real.log (t : ℝ) / (t : ℝ)) ≤ D / 110 :=
      (mul_le_mul_of_nonneg_left h4log hσ0).trans (by nlinarith only [hσ1, hD])
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 9 / 4)).trans_eq
      (by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 392 * u ≤ 1 := by linarith only [hu_le, hD1]
      dsimp only [u] at this; rwa [mul_div_assoc', div_le_one ht_pos] at this
    · rw [rhsT1_def]
      have hterm1 : 9 * σ * Real.sqrt (2 * Real.log ((t : ℝ) / α) / (t : ℝ)) ≤ 8 * D / 100 := by
        rw [show 2 * Real.log ((t : ℝ) / α) / (t : ℝ) = 2 * u by dsimp only [u]; ring,
          Real.sqrt_mul (by norm_num)]
        have hmul : 9 * σ * (Real.sqrt 2 * Real.sqrt u) = 9 * Real.sqrt 2 * (σ * Real.sqrt u) := by
          ring
        rw [hmul]
        have h1 : 9 * Real.sqrt 2 ≤ 27 / 2 := by linarith only [hrt2]
        have h2 := mul_le_mul h1 hsig_sq_u (mul_nonneg hσ0 (Real.sqrt_nonneg u)) (by norm_num)
        linarith only [h2, hD]
      have hterm2 : 7 * Real.sqrt (2 * tildeσ) * (Real.log ((t : ℝ) / α) / (t : ℝ)) ^ (3 / 4 : ℝ) ≤
          10 * D / 100 := by
        change 7 * Real.sqrt (2 * tildeσ) * u ^ (3 / 4 : ℝ) ≤ 10 * D / 100
        have hsq_ti : Real.sqrt (2 * tildeσ) ≤ Real.sqrt 2 * (Real.sqrt σ + Real.sqrt D) := by
          rw [Real.sqrt_mul (by norm_num)]
          refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt htilde).trans ?_)
            (Real.sqrt_nonneg 2)
          refine (Real.sqrt_le_sqrt ?_).trans_eq
            (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg σ) (Real.sqrt_nonneg D)))
          rw [add_sq, Real.sq_sqrt hσ0, Real.sq_sqrt hD.le]
          linarith only [mul_nonneg (Real.sqrt_nonneg σ) (Real.sqrt_nonneg D)]
        have hu34 : u ^ (3 / 4 : ℝ) = Real.sqrt (Real.sqrt u) * Real.sqrt u := by
          by_cases hu0 : u = 0
          · simp [hu0]
          · have hup : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_nn, ← Real.rpow_add hup]
            norm_num
        have hpart_σ : Real.sqrt σ * u ^ (3 / 4 : ℝ) ≤ (σ * Real.sqrt u + u) / 2 := by
          rw [hu34, ← mul_assoc, ← Real.sqrt_mul hσ0]
          have hsq := sq_nonneg (Real.sqrt (σ * Real.sqrt u) - Real.sqrt u)
          rw [sub_sq, Real.sq_sqrt (mul_nonneg hσ0 (Real.sqrt_nonneg u)), Real.sq_sqrt hu_nn] at hsq
          linarith only [hsq]
        have hu_le1 : Real.sqrt (Real.sqrt u) ≤ 1 :=
          (Real.sqrt_le_sqrt ((Real.sqrt_le_sqrt (by linarith only [hu_le, hD1] : u ≤ 1)).trans_eq
            Real.sqrt_one)).trans_eq Real.sqrt_one
        have hsq_u_D : Real.sqrt u ≤ Real.sqrt D / 200 :=
          (Real.sqrt_le_sqrt hu_le).trans_eq (by
            rw [Real.sqrt_div hD.le, show Real.sqrt 40000 = 200 by
              rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
        have hpart_D : Real.sqrt D * u ^ (3 / 4 : ℝ) ≤ D / 200 := by
          rw [hu34]
          have h1 : Real.sqrt (Real.sqrt u) * Real.sqrt u ≤ Real.sqrt D / 200 :=
            (mul_le_mul hu_le1 hsq_u_D (Real.sqrt_nonneg u) zero_le_one).trans_eq (one_mul _)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg D)
          rw [← mul_div_assoc, Real.mul_self_sqrt hD.le] at h2; exact h2
        have hcomb : (Real.sqrt σ + Real.sqrt D) * u ^ (3 / 4 : ℝ) ≤
            (σ * Real.sqrt u + u) / 2 + D / 200 := by rw [add_mul]; linarith only [hpart_σ, hpart_D]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_ti (by norm_num : (0 : ℝ) ≤ 7))
          (Real.rpow_nonneg hu_nn (3 / 4 : ℝ))
        have hmul2 : 7 * (Real.sqrt 2 * (Real.sqrt σ + Real.sqrt D)) * u ^ (3 / 4 : ℝ) =
            7 * Real.sqrt 2 * ((Real.sqrt σ + Real.sqrt D) * u ^ (3 / 4 : ℝ)) := by ring
        rw [hmul2] at hmul
        have hcomb_D : (σ * Real.sqrt u + u) / 2 + D / 200 ≤ 9 * D / 1000 := by
          linarith only [hsig_sq_u, hu_le, hD]
        have h7rt2 : 7 * Real.sqrt 2 ≤ 21 / 2 := by linarith only [hrt2]
        have hnn : 0 ≤ (Real.sqrt σ + Real.sqrt D) * u ^ (3 / 4 : ℝ) := by positivity
        have hfin := hmul.trans (mul_le_mul h7rt2 (hcomb.trans hcomb_D) hnn (by norm_num))
        linarith only [hfin, hD]
      have hterm3 : 11 * Real.log ((t : ℝ) / α) / (t : ℝ) ≤ D / 1000 := by
        rw [mul_div_assoc]; change 11 * u ≤ D / 1000; linarith only [hu_le, hD]
      have hterm4 : 7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) /
          (t : ℝ) ^ (3 / 4 : ℝ) ≤ D / 1000 := by
        have hL_nn : 0 ≤ Real.log ((t : ℝ) / α) := by
          have : 0 ≤ u * (t : ℝ) := mul_nonneg hu_nn ht_pos.le
          dsimp only [u] at this; rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
        have hexp_eq : Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ) =
            Real.sqrt (((K : ℝ) - 1) / Real.sqrt t) * Real.sqrt u := by
          rw [← Real.sqrt_mul (div_nonneg hK1 hsqt_pos.le),
            show ((K : ℝ) - 1) / Real.sqrt t * u =
              (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (Real.sqrt t * t) by
              dsimp only [u]; ring, Real.sqrt_div (mul_nonneg hK1 hL_nn)]
          congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add_one ht_pos.ne',
            ← Real.rpow_mul ht_pos.le]; norm_num
        rw [mul_div_assoc, hexp_eq]
        have hamgm : Real.sqrt (((K : ℝ) - 1) / Real.sqrt t) * Real.sqrt u ≤
            (((K : ℝ) - 1) / Real.sqrt t + u) / 2 := by
          have hsq := sq_nonneg (Real.sqrt (((K : ℝ) - 1) / Real.sqrt t) - Real.sqrt u)
          rw [sub_sq, Real.sq_sqrt (div_nonneg hK1 hsqt_pos.le), Real.sq_sqrt hu_nn] at hsq
          linarith only [hsq]
        linarith only [hamgm, hK_sqrt, hu_le, hD]
      linarith only [hr_t_le, hterm1, hterm2, hterm3, h2K_sqrt, hterm4, hD]
    · rw [rhsT2_def]
      have h48 : 48 / (t : ℝ) * Real.log ((t : ℝ) / α) = 48 * u := by dsimp only [u]; ring
      have h83 : 8 * Real.log (t : ℝ) / (3 * (t : ℝ)) =
          (8 / 3 : ℝ) * (Real.log (t : ℝ) / (t : ℝ)) := by ring
      rw [h48, h83]
      linarith only [hu_le, h2K_sqrt, hr_t_le, hσ_4log, hlogt_div_D, hD]
    · rw [rhsT3_def]
      have h83 : 8 * Real.log (t : ℝ) / (3 * (t : ℝ)) =
          (8 / 3 : ℝ) * (Real.log (t : ℝ) / (t : ℝ)) := by ring
      rw [h83]
      linarith only [h2K_sqrt, hr_t_le, hσ_4log, hlogt_div_D, hD]
  rw [activeStopThreshMax_def]
  refine max_le (max_le (max_le ?_ (max_le ?_ ?_)) ?_) hN68
  · rw [stopThreshT1_def]; exact Nat.sInf_le ⟨by omega, fun t ht ↦ (hstep t ht).2.1⟩
  · rw [stopThreshT2_def]; exact Nat.sInf_le ⟨by omega, fun t ht ↦ (hstep t ht).2.2.1⟩
  · rw [stopThreshT3_def]; exact Nat.sInf_le ⟨by omega, fun t ht ↦ (hstep t ht).2.2.2⟩
  · rw [stopThreshT4_def]; exact Nat.sInf_le ⟨by omega, fun t ht ↦ (hstep t ht).1⟩

private lemma stopThreshT0_zero_le {D σ α : ℝ} {rSeq : ℕ → ℝ} (hD : 0 < D) (hα : 0 < α)
    (hr_nn : ∀ t, 0 ≤ rSeq t) (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT0 D σ α (fun _ ↦ 0) ≤ stopThreshT0 D σ α rSeq := by
  have hm := Nat.sInf_mem (exists_mem_stopThreshT0 hD σ hα hr_tend)
  rw [stopThreshT0_def]
  exact Nat.sInf_le ⟨hm.1, fun t ht ↦ by linarith [hm.2 t ht, hr_nn t]⟩

/-- Nonasymptotic expected stopping-time bound in terms of the exact reference threshold
`stopThreshT0 D σ α rSeq` and the exploration cost `exploreCostT3` with universal numerical
constants (strictly dominating `O(t₀ + ∑ P(E_{t,a*}ᶜ) + T_explore)` for any nonnegative
`rSeq → 0`). -/
theorem expected_stopping_time_bound [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar) {M : ℝ} (hM : 0 < M)
    (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hr_nn : ∀ t, 0 ≤ rSeq t) (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
        (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P ≤
      ENNReal.ofReal (1600000 *
          (stopThreshT0 (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq : ℝ) +
        2 * (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) + 4) := by
  let rTilde : ℕ → ℝ := fun t ↦ if t = 0 then 0 else M / Real.sqrt t
  have hrTilde_tend : Tendsto rTilde atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        |>.congr fun t ↦ (Real.sqrt_eq_rpow (t : ℝ)).symm
    have hdiv : Tendsto (fun t : ℕ ↦ M / Real.sqrt (t : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul M
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [rTilde, show t ≠ 0 by omega]
  have hrTilde_zero : ∀ t : ℕ,
      P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rTilde t)ᶜ = 0 := by
    intro t
    have hnull : P (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rTilde t)ᶜ = 0 := by
      by_cases ht0 : t = 0
      · subst ht0
        have hemp : (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rTilde 0)ᶜ = ∅ := by
          ext ω; simp [regretBoundedEvent_def, rTilde]
        rw [hemp, measure_empty]
      · refine measure_mono_null (fun ω hbad ↦ ?_) (ae_iff.mp (hReg t))
        simp only [Set.mem_compl_iff, regretBoundedEvent_def, Set.mem_ofPred_eq, rTilde, ht0,
          ↓reduceIte, not_le] at hbad
        intro hle
        have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
        have hcnt_le : (sourceCount δ aStar t ω : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast sourceCount_le δ aStar t ω
        have hsq_le : Real.sqrt (sourceCount δ aStar t ω) ≤ Real.sqrt t :=
          Real.sqrt_le_sqrt hcnt_le
        have h1 : indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) ≤ M / Real.sqrt t := by
          have hnum : indivRegret 𝒢 δ pred X₁ X₂ aStar t ω ≤ M * Real.sqrt t :=
            hle.trans (mul_le_mul_of_nonneg_left hsq_le hM.le)
          calc indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ)
              ≤ (M * Real.sqrt t) / (t : ℝ) := div_le_div_of_nonneg_right hnum ht_pos.le
            _ = M / Real.sqrt t := by
                have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
                rw [div_eq_div_iff ht_pos.ne' hsqt_ne, mul_assoc, Real.mul_self_sqrt ht_pos.le]
        linarith
    simp [Measure.real, hnull]
  have hrTilde_sum :
      Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rTilde t)ᶜ) := by
    simp [hrTilde_zero]
  have h1 := (expected_stopping_time_le_thresholds hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hD hr
    hM hReg hc₁ hC hα hα1 hrTilde_tend hrTilde_sum).2
  have hT_le := activeThresholds_le_max_t0_T3 hK hD (discrepancy_le_one hP₁ hP₂ h𝒢 aStar)
    hr (suboptGap_le_discrepancy' hP₁ hP₂ h𝒢 hSym hK aStar) hM (supStd_nonneg P₁ P₂ 𝒢 aStar)
    (supStd_le_one hP₁ hP₂ h𝒢 aStar) (supSecMomStd_le_add hP₁ hP₂ h𝒢 hSym aStar)
    hα hα1 hc₁ hC
  have hm0_le := stopThreshT0_zero_le (σ := supStd P₁ P₂ 𝒢 aStar) hD hα hr_nn hr_tend
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have htsum0 : ∑' t : ℕ, P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rTilde t)ᶜ = 0 := by
    simp [hrTilde_zero]
  rw [htsum0, mul_zero, add_zero]
  have hnat_le :
      max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
        (supSecMomStd P₁ P₂ 𝒢 aStar) α rTilde) (stopThreshT4 α)) 68 ≤
      1600000 * stopThreshT0 (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq +
        exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C :=
    hT_le.trans (max_le ((Nat.mul_le_mul_left 1600000 hm0_le).trans (Nat.le_add_right _ _))
      (Nat.le_add_left _ _))
  have hmax_le :
      ((max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
        (supSecMomStd P₁ P₂ 𝒢 aStar) α rTilde) (stopThreshT4 α)) 68 : ℕ) : ℝ) ≤
      1600000 * (stopThreshT0 (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq : ℝ) +
        (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) := by
    have hcast : ((max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar)
        (supStd P₁ P₂ 𝒢 aStar) (supSecMomStd P₁ P₂ 𝒢 aStar) α rTilde) (stopThreshT4 α)) 68 : ℕ) :
        ℝ) ≤
      ((1600000 * stopThreshT0 (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq +
        exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  linarith

/-! ### Packaged Main Theorem and Adaptivity Gain Bridge -/

/-- Packaged main theorem combining all three guarantees for active sequential nonparametric
two-sample testing:
1. Level-`α` type-I error control under the global null for any admissible prediction, betting, and
   source-selection strategy.
2. Power-one control under the alternative from the `limsup < 0` regret-vs-discrepancy condition
   alone (without extra regret-rate assumptions).
3. Nonasymptotic expected stopping-time upper bound in terms of the exact reference threshold
   `stopThreshT0 D σ α rSeq` and exploration cost `exploreCostT3` under `O(√N_{a*,t})` individual
   regret on `a*` and exploration constant `C ≥ K(c₁ + 40K) + ...`. -/
theorem main_theorem [IsProbabilityMeasure P] [NeZero K]
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    {α : ℝ} (hα : 0 < α) :
    (∀ {bet : ℕ → Ω → ℝ}, IsBetStrategy ℱ bet →
      IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ → GlobalNull P₁ P₂ →
        P.real {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} ≤ α ∧
        P {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} ≤ ENNReal.ofReal α) ∧
    (0 ≤ C → IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ →
      IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C →
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar →
      (∀ᵐ ω ∂P, Filter.limsup (fun t : ℕ ↦
        indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) -
        discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ))) atTop < 0) →
        P {ω | asn2tStoppingTime
          (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} = 1 ∧
        P.real {ω | asn2tStoppingTime
          (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} = 1) ∧
    (2 ≤ K → α ≤ 1 → IsSymmetricTestClass 𝒢 →
      IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ →
      IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C →
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar →
      0 < discrepancy P₁ P₂ 𝒢 aStar → 0 < suboptGap P₁ P₂ 𝒢 aStar →
      ∀ {M c₁ : ℝ}, 0 < M →
        (∀ s, ∀ᵐ ω ∂P,
          indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω)) →
        2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁ →
        (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
          4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C →
        (∀ t, 0 ≤ rSeq t) → Tendsto rSeq atTop (𝓝 0) →
        ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
            (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P ≤
          ENNReal.ofReal (1600000 *
              (stopThreshT0 (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq : ℝ) +
            2 * (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) + 4)) := by
  refine ⟨fun hbet hSrc hNull ↦ level_alpha_control hSrc hP₁ h𝒢 hpred hbet hNull hα,
    fun hC hSrc hPol hgStar hcond ↦
      power_one_control hSrc hP₁ hP₂ h𝒢 hpred hC hPol hgStar hcond hα,
    fun hK hα1 hSym hSrc hPol hgStar hD hr _ _ hM hReg hc₁ hC hr_nn hr_tend ↦
      expected_stopping_time_bound hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hD hr hM hReg hc₁ hC
        hα hα1 hr_nn hr_tend⟩

/-- Expected stopping-time upper-bound bridge to the passive single-source threshold: comparing the
active test against a passive test on any suboptimal source `k ≠ a*` with `σ_{a*} ≤ σ_k` and
`tildeσ_{a*} ≤ tildeσ_k`, the active expected stopping time is bounded by the passive threshold
`max (passiveStopThreshMax ...) (stopThreshT4 α)` plus `adaptivityOverhead K r α` (of order
`(K^2 / r^2) (log(1/α))^(2/3)`) and `O(1)` exploration/tail constants independent of `α`. -/
theorem gain_of_adaptivity_upper_bound [IsProbabilityMeasure P] [NeZero K] (hK : 2 ≤ K)
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (hP₁ : ∀ j, IsProbabilityMeasure (P₁ j))
    (hP₂ : ∀ j, IsProbabilityMeasure (P₂ j)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) {k : Fin K} (hk : k ≠ aStar)
    (hDk : 0 < discrepancy P₁ P₂ 𝒢 k) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar)
    (hσ : supStd P₁ P₂ 𝒢 aStar ≤ supStd P₁ P₂ 𝒢 k)
    (htilde : supSecMomStd P₁ P₂ 𝒢 aStar ≤ supSecMomStd P₁ P₂ 𝒢 k)
    {M : ℝ} (hM : 0 < M)
    (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hr_tend : Tendsto rSeq atTop (𝓝 0))
    (hr_sum : Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ)) :
    ∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
        (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P ≤
      ENNReal.ofReal (
        ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
          (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) : ℕ) : ℝ) +
        (adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α : ℝ) +
        (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) +
        3 * ∑' t : ℕ, P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ + 72) := by
  have hD : 0 < discrepancy P₁ P₂ 𝒢 aStar := by
    linarith [discrepancy_add_suboptGap_le (P₁ := P₁) (P₂ := P₂) (𝒢 := 𝒢) hk]
  have h1 := (expected_stopping_time_le_thresholds hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hD hr
    hM hReg hc₁ hC hα hα1 hr_tend hr_sum).2
  have hpass := max_activeStopThreshMax_T4_le_passive_add (by omega : 1 ≤ K) hDk hr
    (suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK aStar)
    (discrepancy_add_suboptGap_le (P₁ := P₁) (P₂ := P₂) (𝒢 := 𝒢) hk) hσ htilde hα hα1 hr_tend
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hnat : max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar)
      (supStd P₁ P₂ 𝒢 aStar) (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq) (stopThreshT4 α)) 68 ≤
    max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
      (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) +
      adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α + 68 :=
    max_le (hpass.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  have hT_le :
      ((max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
        (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq) (stopThreshT4 α)) 68 : ℕ) : ℝ) ≤
      ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) : ℕ) : ℝ) +
        (adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α : ℝ) + 68 := by
    have hcast : ((max (max (activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar)
        (supStd P₁ P₂ 𝒢 aStar) (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq) (stopThreshT4 α)) 68 : ℕ) : ℝ) ≤
      ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) +
        adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α + 68 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
  linarith

/-- Eventual normalized comparison of the active expected stopping time against the passive
single-source upper-bound threshold as `α → 0⁺`: for every `ε > 0`, eventually as `α → 0⁺`,
`𝔼[τ^{ASN2T}(α)] / log(1/α) ≤ (passiveUpperBound(α) / log(1/α)) + ε`. -/
theorem eventually_expected_stopping_time_div_log_le_passive [IsProbabilityMeasure P] [NeZero K]
    (hK : 2 ≤ K) (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ j, IsProbabilityMeasure (P₁ j)) (hP₂ : ∀ j, IsProbabilityMeasure (P₂ j))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢)
    (hpred : IsPredStrategy ℱ 𝒢 pred) (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) {k : Fin K} (hk : k ≠ aStar)
    (hDk : 0 < discrepancy P₁ P₂ 𝒢 k) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar)
    (hσ : supStd P₁ P₂ 𝒢 aStar ≤ supStd P₁ P₂ 𝒢 k)
    (htilde : supSecMomStd P₁ P₂ 𝒢 aStar ≤ supSecMomStd P₁ P₂ 𝒢 k)
    {M : ℝ} (hM : 0 < M)
    (hReg : ∀ s, ∀ᵐ ω ∂P,
      indivRegret 𝒢 δ pred X₁ X₂ aStar s ω ≤ M * Real.sqrt (sourceCount δ aStar s ω))
    {c₁ : ℝ} (hc₁ : 2560 / suboptGap P₁ P₂ 𝒢 aStar ^ 2 ≤ c₁)
    (hC : (K : ℝ) * (c₁ + 40 * (K : ℝ)) +
      4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ))) ≤ C)
    (hr_tend : Tendsto rSeq atTop (𝓝 0))
    (hr_sum : Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
          (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P).toReal /
        Real.log (1 / α) ≤
      ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) : ℕ) : ℝ) / Real.log (1 / α) + ε := by
  let S_reg : ℝ := 3 * ∑' t : ℕ, P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ
  let T_const : ℕ := exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C + Nat.ceil S_reg + 72
  have hS_nn : 0 ≤ S_reg := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ measureReal_nonneg)
  have hover := (tendsto_adaptivityOverhead_div_log_zero K (suboptGap P₁ P₂ 𝒢 aStar)
    T_const).eventually (gt_mem_nhds hε)
  have hIoo : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), α ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      α h0 h1 using ⟨h0, h1⟩
  filter_upwards [hIoo, hover] with α ⟨hα0, hα1⟩ hlt
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
  have hbd := gain_of_adaptivity_upper_bound hK hSrc hP₁ hP₂ h𝒢 hSym hpred hPol hgStar hk hDk hr
    hσ htilde hM hReg hc₁ hC hα0 hα1.le hr_tend hr_sum
  have htoReal :
      (∫⁻ ω, ENat.toENNReal (asn2tStoppingTime
          (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P).toReal ≤
      ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) : ℕ) : ℝ) +
      ((adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α + T_const : ℕ) : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    have hRHS_nn : 0 ≤ ((max (passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq) (stopThreshT4 α) : ℕ) : ℝ) +
        (adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α : ℝ) +
        (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) + S_reg + 72 := by positivity
    rw [ENNReal.toReal_ofReal hRHS_nn] at h1
    have hceil : S_reg ≤ (Nat.ceil S_reg : ℝ) := Nat.le_ceil S_reg
    have hT_cast : ((adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α + T_const : ℕ) : ℝ) =
        (adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α : ℝ) +
        (exploreCostT3 K M (suboptGap P₁ P₂ 𝒢 aStar) c₁ C : ℝ) + (Nat.ceil S_reg : ℝ) + 72 := by
      dsimp only [T_const]; push_cast; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right htoReal hL_pos.le
  rw [add_div] at hdiv; linarith

end ExpectedStoppingTimeBounds

end Papers.arxiv_2512_22403

end
