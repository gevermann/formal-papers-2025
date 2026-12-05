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

public import Papers.arxiv_2512_22403.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active Sequential Testing Policy, Betting Wealth, ONS Strategy, and Stopping Time

Formalizes the active sequential two-sample testing protocol, empirical statistics, ONS betting
strategy, and vanishing greedy source-selection policy of `arXiv:2512.22403` (`arXiv_v0.tex`,
Section IV-A and Sections VI-A, VI-B, and VI-D3):

1. **Paired differences and betting wealth**: `roundDiff`, `selectedDiff`, `wealthProcess`,
   nonnegativity, and `ℱ`-adaptedness.
2. **Online Newton Step (ONS) betting strategy**: `onsBetPred`, its admissibility
   `isBetStrategy_onsBetPred`, bridge to `OnlineNewton`, and quadratic/linear failure-event
   decomposition `onsWealth_lt_subset_events` (`wealthSmallQuadEvent`, `wealthSmallLinearEvent`,
   `wealthNegSumEvent`).
3. **Stopping time and empirical source selection**: `asn2tStoppingTime`, `sourceCount`,
   `sourceEmpiricalMean`, deterministic tie-broken `exploitSource`, `indivRegret`,
   `exploreRate`, `proposedExploreConst`, and `IsVanishingGreedyPolicy`.

## Main declarations

- `Papers.arxiv_2512_22403.roundDiff`, `Papers.arxiv_2512_22403.selectedDiff`,
  `Papers.arxiv_2512_22403.wealthProcess`, `Papers.arxiv_2512_22403.onsBetPred`,
  `Papers.arxiv_2512_22403.asn2tStoppingTime`
- `Papers.arxiv_2512_22403.wealthSmallQuadEvent`,
  `Papers.arxiv_2512_22403.wealthSmallLinearEvent`,
  `Papers.arxiv_2512_22403.wealthNegSumEvent`,
  `Papers.arxiv_2512_22403.onsWealth_lt_subset_events`
- `Papers.arxiv_2512_22403.sourceCount`, `Papers.arxiv_2512_22403.sourceEmpiricalMean`,
  `Papers.arxiv_2512_22403.exploitSource`, `Papers.arxiv_2512_22403.indivRegret`,
  `Papers.arxiv_2512_22403.exploreRate`, `Papers.arxiv_2512_22403.proposedExploreConst`,
  `Papers.arxiv_2512_22403.IsVanishingGreedyPolicy`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Section IV-A (`\label{sec:main_results}`),
  `\label{eq:individual_regret}`, Section VI-A (`\label{a:proposed_test}`), Definition 2 in
  Section VI-B (`\label{a:ons_betting}`), and Section VI-D3 (`\label{a:proof_of_expect_stop_time}`,
  definitions of `D_{t,1}`, `D_{t,2}`, `D_{t,3}`).

## Formalization notes

- Section VI-B (`\label{a:ons_betting}`, Definition 2) writes `- (2 / (2 - log 3)) * z_t / a_t`
  with `z_t = v_t / (1 + v_t * λ_t)` (gradient descent on log-wealth) and states an unshifted
  `- log t` bound at `t = 1`; `onsBetPred` uses the gradient-ascent ONS bettor from
  `PaperLib.Statistics.CoinBetting.OnlineNewton` with the `12 * log t` regret bound for `t ≥ 2`
  (see `README.md#formalization-notes` Item 1).
- `onsWealth_lt_subset_events` uses `≤` in `D_{t,1}` so zero-sum paths are covered without `0 / 0`.
- `IsVanishingGreedyPolicy` breaks empirical-mean ties deterministically via the smallest
  maximizing index `exploitSource`, making conditional selection probabilities sum to `1`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_22403

/-! ### Paired Differences and Predictable Betting Wealth -/

section WealthAndBetting

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ}

/-- Pair test-function difference `pred s k ω (X₁ s k ω) - pred s k ω (X₂ s k ω)` at
`0`-indexed round `s`. -/
def roundDiff (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (k : Fin K) (ω : Ω) : ℝ :=
  pred s k ω (X₁ s k ω) - pred s k ω (X₂ s k ω)

lemma roundDiff_def (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (k : Fin K) (ω : Ω) :
    roundDiff pred X₁ X₂ s k ω = pred s k ω (X₁ s k ω) - pred s k ω (X₂ s k ω) :=
  rfl

/-- Difference `roundDiff pred X₁ X₂ s (δ s ω) ω` from the selected source `δ s ω`. -/
def selectedDiff (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (s : ℕ) (ω : Ω) : ℝ :=
  roundDiff pred X₁ X₂ s (δ s ω) ω

lemma selectedDiff_def (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (s : ℕ) (ω : Ω) :
    selectedDiff δ pred X₁ X₂ s ω = roundDiff pred X₁ X₂ s (δ s ω) ω :=
  rfl

lemma selectedDiff_eq_sum_ite (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (s : ℕ) (ω : Ω) :
    selectedDiff δ pred X₁ X₂ s ω =
      ∑ k : Fin K, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
  simp [selectedDiff_def]

lemma roundDiff_mem_Icc [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (k : Fin K) (ω : Ω) :
    roundDiff pred X₁ X₂ s k ω ∈ Set.Icc (-1 : ℝ) 1 :=
  h𝒢.sub_mem_Icc ((hpred s k).1 ω) (X₁ s k ω) (X₂ s k ω)

lemma abs_roundDiff_le_one [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (k : Fin K) (ω : Ω) :
    |roundDiff pred X₁ X₂ s k ω| ≤ 1 :=
  abs_le.mpr (roundDiff_mem_Icc h𝒢 hpred X₁ X₂ s k ω)

lemma selectedDiff_mem_Icc [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (ω : Ω) :
    selectedDiff δ pred X₁ X₂ s ω ∈ Set.Icc (-1 : ℝ) 1 :=
  roundDiff_mem_Icc h𝒢 hpred X₁ X₂ s (δ s ω) ω

lemma abs_selectedDiff_le_one [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (ω : Ω) :
    |selectedDiff δ pred X₁ X₂ s ω| ≤ 1 :=
  abs_le.mpr (selectedDiff_mem_Icc h𝒢 δ hpred X₁ X₂ s ω)

lemma measurable_roundDiff [m𝒳 : MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) (s : ℕ) (k : Fin K) :
    Measurable[ℱ (s + 1)] (roundDiff pred X₁ X₂ s k) := by
  have hm : Measurable[(ℱ s).prod m𝒳] (fun p : Ω × 𝒳 ↦ pred s k p.1 p.2) := (hpred s k).2
  have h1 : Measurable[ℱ (s + 1)] (fun ω ↦ pred s k ω (X₁ s k ω)) :=
    hm.comp (@Measurable.prodMk Ω (ℱ (s + 1)) Ω 𝒳 (ℱ s) m𝒳 id (X₁ s k)
      (fun t ht ↦ ℱ.mono (Nat.le_succ s) t ht) (hSrc.measurable_sample₁ s k))
  have h2 : Measurable[ℱ (s + 1)] (fun ω ↦ pred s k ω (X₂ s k ω)) :=
    hm.comp (@Measurable.prodMk Ω (ℱ (s + 1)) Ω 𝒳 (ℱ s) m𝒳 id (X₂ s k)
      (fun t ht ↦ ℱ.mono (Nat.le_succ s) t ht) (hSrc.measurable_sample₂ s k))
  exact h1.sub h2

lemma stronglyMeasurable_roundDiff [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) (s : ℕ) (k : Fin K) :
    StronglyMeasurable[ℱ (s + 1)] (roundDiff pred X₁ X₂ s k) :=
  (measurable_roundDiff hSrc hpred s k).stronglyMeasurable

lemma stronglyMeasurable_selectedDiff [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) (s : ℕ) :
    StronglyMeasurable[ℱ (s + 1)] (selectedDiff δ pred X₁ X₂ s) := by
  have heq : selectedDiff δ pred X₁ X₂ s =
      ∑ k : Fin K, {ω | δ s ω = k}.indicator (roundDiff pred X₁ X₂ s k) := by
    ext ω; simp [selectedDiff_eq_sum_ite, Finset.sum_apply, Set.indicator_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun k _ ↦
    (stronglyMeasurable_roundDiff hSrc hpred s k).indicator (hSrc.measurableSet_selection s k)

lemma measurable_selectedDiff [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) (s : ℕ) :
    Measurable[ℱ (s + 1)] (selectedDiff δ pred X₁ X₂ s) :=
  (stronglyMeasurable_selectedDiff hSrc hpred s).measurable

/-- Data-driven betting wealth process starting from `W 0 = 1` and evolving via
`W (t + 1) = W t * (1 + bet t * selectedDiff δ pred X₁ X₂ t)`. -/
def wealthProcess (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (bet : ℕ → Ω → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) : ℕ → Ω → ℝ :=
  bettingWealthProcess (selectedDiff δ pred X₁ X₂) bet 0

lemma wealthProcess_def (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (bet : ℕ → Ω → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) :
    wealthProcess δ pred bet X₁ X₂ = bettingWealthProcess (selectedDiff δ pred X₁ X₂) bet 0 :=
  rfl

@[simp, grind =]
lemma wealthProcess_zero (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (bet : ℕ → Ω → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) :
    wealthProcess δ pred bet X₁ X₂ 0 = 1 :=
  rfl

@[simp, grind =]
lemma wealthProcess_succ (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (bet : ℕ → Ω → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    wealthProcess δ pred bet X₁ X₂ (t + 1) ω =
      wealthProcess δ pred bet X₁ X₂ t ω *
        (1 + bet t ω * selectedDiff δ pred X₁ X₂ t ω) := by
  simp only [wealthProcess_def, bettingWealthProcess_succ, sub_zero]

lemma wealthProcess_eq_prod (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (bet : ℕ → Ω → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    wealthProcess δ pred bet X₁ X₂ t ω =
      ∏ s ∈ Finset.range t, (1 + bet s ω * selectedDiff δ pred X₁ X₂ s ω) := by
  simpa only [wealthProcess_def, sub_zero] using
    bettingWealthProcess_eq_prod (selectedDiff δ pred X₁ X₂) bet 0 t ω

lemma wealthProcess_nonneg [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {bet : ℕ → Ω → ℝ} (hbet : IsBetStrategy ℱ bet)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    0 ≤ wealthProcess δ pred bet X₁ X₂ t ω := by
  rw [wealthProcess_eq_prod]
  refine Finset.prod_nonneg fun s _ ↦ ?_
  have hb : |bet s ω| ≤ 1 := abs_le.mpr ((hbet s).2 ω)
  have hv : |selectedDiff δ pred X₁ X₂ s ω| ≤ 1 := abs_selectedDiff_le_one h𝒢 δ hpred X₁ X₂ s ω
  have hmul : |bet s ω * selectedDiff δ pred X₁ X₂ s ω| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (bet s ω), abs_nonneg (selectedDiff δ pred X₁ X₂ s ω)]
  linarith [(abs_le.mp hmul).1]

lemma stronglyAdapted_wealthProcess [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    {bet : ℕ → Ω → ℝ} (hbet : IsBetStrategy ℱ bet) :
    StronglyAdapted ℱ (wealthProcess δ pred bet X₁ X₂) :=
  stronglyAdapted_bettingWealthProcess (stronglyMeasurable_selectedDiff hSrc hpred)
    (fun s ↦ (hbet s).1)

/-- Online Newton Step (ONS) predictable betting strategy applied to the observed sequence
`s ↦ selectedDiff δ pred X₁ X₂ s ω`. -/
noncomputable def onsBetPred (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) : ℝ :=
  onsBet (fun s ↦ selectedDiff δ pred X₁ X₂ s ω) t

lemma onsBetPred_def (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    onsBetPred δ pred X₁ X₂ t ω = onsBet (fun s ↦ selectedDiff δ pred X₁ X₂ s ω) t :=
  rfl

lemma onsBetPred_mem_Icc_half (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    onsBetPred δ pred X₁ X₂ t ω ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  onsBet_mem_Icc _ t

lemma onsBetPred_mem_Icc (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    onsBetPred δ pred X₁ X₂ t ω ∈ Set.Icc (-1 : ℝ) 1 :=
  let h := onsBetPred_mem_Icc_half δ pred X₁ X₂ t ω
  ⟨by linarith [h.1], by linarith [h.2]⟩

lemma isBetStrategy_onsBetPred [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) :
    IsBetStrategy ℱ (onsBetPred δ pred X₁ X₂) := fun t ↦
  ⟨stronglyAdapted_onsBet (stronglyMeasurable_selectedDiff hSrc hpred) t,
    onsBetPred_mem_Icc δ pred X₁ X₂ t⟩

theorem wealthProcess_onsBetPred_eq_onsWealth (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω =
      onsWealth (fun s ↦ selectedDiff δ pred X₁ X₂ s ω) t := by
  rw [wealthProcess_def]
  exact (onsWealth_eq_bettingWealthProcess (selectedDiff δ pred X₁ X₂) t ω).symm

/-- Quadratic ONS wealth lower bound for `2 ≤ t`:
`exp ((t / 8) * ((∑ s < t, selectedDiff δ pred X₁ X₂ s ω) / t) ^ 2 - 12 * log t) ≤ W_t(ω)`. -/
theorem onsWealth_growth_lower_bound [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    {t : ℕ} (ht : 2 ≤ t) (ω : Ω) :
    Real.exp ((t : ℝ) / 8 *
        ((∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω) / t) ^ 2 -
        12 * Real.log t) ≤
      wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω := by
  rw [wealthProcess_onsBetPred_eq_onsWealth]
  exact onsWealth_ge_exp_quad_sub_twelve_log ht fun s _ ↦
    selectedDiff_mem_Icc h𝒢 δ hpred X₁ X₂ s ω

/-- Quadratic low-mean event `D_{t,1}` from the ONS stopping-time decomposition. -/
def wealthSmallQuadEvent (V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) : Set Ω :=
  {ω | ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω) ^ 2 ≤
    48 * ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω ^ 2) *
      ((t : ℝ)⁻¹ * Real.log (t / α))}

/-- Linear low-sum event `D_{t,2}` from the ONS stopping-time decomposition. -/
def wealthSmallLinearEvent (V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) : Set Ω :=
  {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω < 48 * (t : ℝ)⁻¹ * Real.log (t / α)}

/-- Negative-sum event `D_{t,3}` from the ONS stopping-time decomposition. -/
def wealthNegSumEvent (V : ℕ → Ω → ℝ) (t : ℕ) : Set Ω :=
  {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω < 0}

lemma wealthSmallQuadEvent_def (V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) :
    wealthSmallQuadEvent V α t =
      {ω | ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω) ^ 2 ≤
        48 * ((t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω ^ 2) *
          ((t : ℝ)⁻¹ * Real.log (t / α))} :=
  rfl

lemma wealthSmallLinearEvent_def (V : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) :
    wealthSmallLinearEvent V α t =
      {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω < 48 * (t : ℝ)⁻¹ * Real.log (t / α)} :=
  rfl

lemma wealthNegSumEvent_def (V : ℕ → Ω → ℝ) (t : ℕ) :
    wealthNegSumEvent V t = {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, V s ω < 0} :=
  rfl

/-- Decomposition of the non-stopping event `{ω | wealthProcess ... t ω < 1 / α}` (`2 ≤ t`) into
`D_{t,1} ∪ D_{t,2} ∪ D_{t,3}` via the Cutkosky–Orabona ONS regret bounds (`OnlineNewton`). -/
theorem onsWealth_lt_subset_events [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {t : ℕ} (ht : 2 ≤ t) :
    {ω | wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω < 1 / α} ⊆
      wealthSmallQuadEvent (selectedDiff δ pred X₁ X₂) α t ∪
        wealthSmallLinearEvent (selectedDiff δ pred X₁ X₂) α t ∪
        wealthNegSumEvent (selectedDiff δ pred X₁ X₂) t := by
  intro ω hlt
  let V := selectedDiff δ pred X₁ X₂
  let v : ℕ → ℝ := fun s ↦ V s ω
  have hv : ∀ s < t, v s ∈ Set.Icc (-1 : ℝ) 1 := fun s _ ↦
    selectedDiff_mem_Icc h𝒢 δ hpred X₁ X₂ s ω
  have hW_eq : wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω = onsWealth v t :=
    wealthProcess_onsBetPred_eq_onsWealth δ pred X₁ X₂ t ω
  have hW_pos : 0 < onsWealth v t := onsWealth_pos hv
  have hlogW : onsLogWealth v t < Real.log (1 / α) := by
    rw [onsLogWealth_eq_log_onsWealth hv]
    exact Real.log_lt_log hW_pos (hW_eq ▸ hlt)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_div : Real.log ((t : ℝ) / α) = Real.log t + Real.log (1 / α) := by
    rw [div_eq_mul_one_div, Real.log_mul ht_pos.ne' (one_div_pos.mpr hα).ne']
  have hlog_inv_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα hα1)
  set S : ℝ := ∑ s ∈ Finset.range t, v s
  set Q : ℝ := ∑ s ∈ Finset.range t, v s ^ 2
  by_cases hB : |S| ≤ Q
  · left; left
    rw [wealthSmallQuadEvent_def, Set.mem_ofPred_eq]
    change ((t : ℝ)⁻¹ * S) ^ 2 ≤ 48 * ((t : ℝ)⁻¹ * Q) * ((t : ℝ)⁻¹ * Real.log ((t : ℝ) / α))
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ ↦ sq_nonneg (v s) : 0 ≤ Q) with
        hQ0 | hQpos
    · have hS0 : S = 0 := abs_eq_zero.mp (le_antisymm (hQ0 ▸ hB) (abs_nonneg _))
      simp [hS0, show Q = 0 from hQ0.symm]
    · have hreg := ons_logWealth_ge_div_sum_sq_sub_twelve_log ht hv hB hQpos
      change S ^ 2 / (4 * Q) - 12 * Real.log t ≤ onsLogWealth v t at hreg
      have hdiv : S ^ 2 / (4 * Q) < 12 * Real.log ((t : ℝ) / α) := by
        rw [hlog_div]; linarith
      have hmul := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hQpos)).mp hdiv
      have hsq : ((t : ℝ)⁻¹ * S) ^ 2 = (t : ℝ)⁻¹ ^ 2 * S ^ 2 := by ring
      have hrhs : 48 * ((t : ℝ)⁻¹ * Q) * ((t : ℝ)⁻¹ * Real.log ((t : ℝ) / α)) =
          (t : ℝ)⁻¹ ^ 2 * (12 * Real.log ((t : ℝ) / α) * (4 * Q)) := by ring
      rw [hsq, hrhs]
      exact mul_le_mul_of_nonneg_left hmul.le (sq_nonneg _)
  · push Not at hB
    by_cases hS0 : 0 ≤ S
    · left; right
      rw [wealthSmallLinearEvent_def, Set.mem_ofPred_eq]
      change (t : ℝ)⁻¹ * S < 48 * (t : ℝ)⁻¹ * Real.log ((t : ℝ) / α)
      have hC1 : Q ≤ S := (abs_of_nonneg hS0 ▸ hB).le
      have hreg := ons_logWealth_ge_quarter_sum_sub_twelve_log ht hv hC1
      change (1 / 4 : ℝ) * S - 12 * Real.log t ≤ onsLogWealth v t at hreg
      have hS_lt : S < 48 * Real.log ((t : ℝ) / α) := by
        rw [hlog_div]; linarith
      calc (t : ℝ)⁻¹ * S < (t : ℝ)⁻¹ * (48 * Real.log ((t : ℝ) / α)) :=
            mul_lt_mul_of_pos_left hS_lt (inv_pos.mpr ht_pos)
        _ = 48 * (t : ℝ)⁻¹ * Real.log ((t : ℝ) / α) := by ring
    · right
      rw [wealthNegSumEvent_def, Set.mem_ofPred_eq]
      change (t : ℝ)⁻¹ * S < 0
      exact mul_neg_of_pos_of_neg (inv_pos.mpr ht_pos) (not_le.mp hS0)

end WealthAndBetting

/-! ### Stopping Time, Empirical Source Selection, Regret, and Exploration Schedule -/

section StoppingAndPolicy

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ}

/-- Active sequential two-sample test stopping time
`τ^(ASN2T) := inf {t ≥ 1 : W t ≥ 1 / α}` (`⊤` in `WithTop ℕ` if never crossed). -/
noncomputable def asn2tStoppingTime (W : ℕ → Ω → ℝ) (α : ℝ) : Ω → WithTop ℕ :=
  hittingAfter W (Set.Ici (1 / α)) 1

lemma asn2tStoppingTime_def (W : ℕ → Ω → ℝ) (α : ℝ) :
    asn2tStoppingTime W α = hittingAfter W (Set.Ici (1 / α)) 1 :=
  rfl

lemma one_le_asn2tStoppingTime (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ asn2tStoppingTime W α ω :=
  le_hittingAfter ω

lemma isStoppingTime_asn2tStoppingTime {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Adapted ℱ W) (α : ℝ) :
    IsStoppingTime ℱ (asn2tStoppingTime W α) :=
  hW.isStoppingTime_hittingAfter measurableSet_Ici

lemma asn2tStoppingTime_eq_top_iff (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    asn2tStoppingTime W α ω = ⊤ ↔ ∀ t : ℕ, 1 ≤ t → W t ω < 1 / α := by
  simp [asn2tStoppingTime_def, hittingAfter_eq_top_iff]

lemma asn2tStoppingTime_lt_top_iff_exists (W : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    asn2tStoppingTime W α ω < ⊤ ↔ ∃ t : ℕ, 1 ≤ t ∧ 1 / α ≤ W t ω := by
  rw [lt_top_iff_ne_top, ne_eq, asn2tStoppingTime_eq_top_iff]
  push Not
  rfl

lemma lt_asn2tStoppingTime_iff (W : ℕ → Ω → ℝ) (α : ℝ) {t : ℕ} {ω : Ω} :
    (t : WithTop ℕ) < asn2tStoppingTime W α ω ↔ ∀ s : ℕ, 1 ≤ s → s ≤ t → W s ω < 1 / α := by
  have h := hittingAfter_le_iff (u := W) (s := Set.Ici (1 / α)) (n := 1) (i := t) (ω := ω)
  rw [← not_le, asn2tStoppingTime_def]
  have h' : ¬ hittingAfter W (Set.Ici (1 / α)) 1 ω ≤ (t : WithTop ℕ) ↔
      ¬ ∃ j ∈ Set.Icc 1 t, W j ω ∈ Set.Ici (1 / α) := not_congr h
  rw [h']
  push Not
  simp only [Set.mem_Icc, Set.mem_Ici, and_imp, not_le]

lemma wealth_lt_of_lt_asn2tStoppingTime (W : ℕ → Ω → ℝ) (α : ℝ) {t : ℕ} (ht : 1 ≤ t) {ω : Ω}
    (hτ : (t : WithTop ℕ) < asn2tStoppingTime W α ω) :
    W t ω < 1 / α :=
  (lt_asn2tStoppingTime_iff W α).mp hτ t ht le_rfl

lemma measurableSet_lt_asn2tStoppingTime {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Adapted ℱ W) (α : ℝ) (t : ℕ) :
    MeasurableSet {ω | (t : WithTop ℕ) < asn2tStoppingTime W α ω} := by
  have heq : {ω | (t : WithTop ℕ) < asn2tStoppingTime W α ω} =
      {ω | asn2tStoppingTime W α ω ≤ (t : WithTop ℕ)}ᶜ := by
    ext ω; simp
  rw [heq]
  exact (ℱ.le t _ ((isStoppingTime_asn2tStoppingTime hW α) t)).compl

/-- Number of rounds `s < t` during which source `k` was selected: `N_{k,t}`. -/
def sourceCount (δ : ℕ → Ω → Fin K) (k : Fin K) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ s ∈ Finset.range t, if δ s ω = k then 1 else 0

lemma sourceCount_def (δ : ℕ → Ω → Fin K) (k : Fin K) (t : ℕ) (ω : Ω) :
    sourceCount δ k t ω = ∑ s ∈ Finset.range t, if δ s ω = k then 1 else 0 :=
  rfl

@[simp, grind =]
lemma sourceCount_zero (δ : ℕ → Ω → Fin K) (k : Fin K) (ω : Ω) :
    sourceCount δ k 0 ω = 0 := by
  simp [sourceCount_def]

@[simp, grind =]
lemma sourceCount_succ (δ : ℕ → Ω → Fin K) (k : Fin K) (t : ℕ) (ω : Ω) :
    sourceCount δ k (t + 1) ω = sourceCount δ k t ω + if δ t ω = k then 1 else 0 := by
  rw [sourceCount_def, Finset.sum_range_succ, sourceCount_def]

lemma sourceCount_le (δ : ℕ → Ω → Fin K) (k : Fin K) (t : ℕ) (ω : Ω) :
    sourceCount δ k t ω ≤ t := by
  calc sourceCount δ k t ω ≤ ∑ _s ∈ Finset.range t, 1 :=
        Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
    _ = t := by simp

lemma sum_sourceCount_eq (δ : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ∑ k : Fin K, sourceCount δ k t ω = t := by
  simp only [sourceCount_def]
  rw [Finset.sum_comm]
  simp

lemma monotone_sourceCount (δ : ℕ → Ω → Fin K) (k : Fin K) (ω : Ω) :
    Monotone (fun t ↦ sourceCount δ k t ω) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [sourceCount_succ]
  exact Nat.le_add_right _ _

lemma measurable_sourceCount [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (k : Fin K) (t : ℕ) :
    Measurable[ℱ t] (sourceCount δ k t) := by
  have heq : sourceCount δ k t = fun ω ↦ ∑ s ∈ Finset.range t,
      if δ s ω = k then (1 : ℕ) else 0 := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun s hs ↦ by
    have hsm : Measurable[ℱ t] (fun ω ↦ if δ s ω = k then (1 : ℕ) else 0) :=
      Measurable.ite
        ((ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))) _
          (hSrc.measurableSet_selection s k))
        measurable_const measurable_const
    exact hsm

/-- Empirical mean `μ̂_{k, t}` (`⊥` in `WithBot ℝ` when `sourceCount δ k t ω = 0`). -/
noncomputable def sourceEmpiricalMean (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) : WithBot ℝ :=
  if sourceCount δ k t ω = 0 then ⊥
  else (((∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) /
    (sourceCount δ k t ω : ℝ) : ℝ) : WithBot ℝ)

lemma sourceEmpiricalMean_def (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ k t ω =
      if sourceCount δ k t ω = 0 then ⊥
      else (((∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) /
        (sourceCount δ k t ω : ℝ) : ℝ) : WithBot ℝ) :=
  rfl

@[simp, grind =]
lemma sourceEmpiricalMean_zero (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ k 0 ω = ⊥ := by
  simp [sourceEmpiricalMean_def]

lemma sourceEmpiricalMean_eq_bot_iff (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ k t ω = ⊥ ↔ sourceCount δ k t ω = 0 := by
  rw [sourceEmpiricalMean_def]
  split_ifs with h
  · simp [h]
  · simp [h, WithBot.coe_ne_bot]

lemma sourceEmpiricalMean_eq_coe_of_pos {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {k : Fin K} {t : ℕ} {ω : Ω}
    (hpos : 0 < sourceCount δ k t ω) :
    sourceEmpiricalMean δ pred X₁ X₂ k t ω =
      (((∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) /
        (sourceCount δ k t ω : ℝ) : ℝ) : WithBot ℝ) := by
  rw [sourceEmpiricalMean_def]
  simp only [hpos.ne', ↓reduceIte]

lemma sourceEmpiricalMean_le_iff (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (m j : Fin K) (t : ℕ) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ m t ω ≤ sourceEmpiricalMean δ pred X₁ X₂ j t ω ↔
      sourceCount δ m t ω = 0 ∨
        (0 < sourceCount δ m t ω ∧ 0 < sourceCount δ j t ω ∧
          (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
            (sourceCount δ m t ω : ℝ) ≤
          (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
            (sourceCount δ j t ω : ℝ)) := by
  rw [sourceEmpiricalMean_def, sourceEmpiricalMean_def]
  split_ifs with hm hj hj
  · simp [hm]
  · simp [hm]
  · have hm_pos : 0 < sourceCount δ m t ω := Nat.pos_of_ne_zero hm
    simp [hm, hj, WithBot.coe_ne_bot]
  · have hm_pos : 0 < sourceCount δ m t ω := Nat.pos_of_ne_zero hm
    have hj_pos : 0 < sourceCount δ j t ω := Nat.pos_of_ne_zero hj
    simp [hm, hm_pos, hj_pos]

lemma sourceEmpiricalMean_lt_iff (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (m j : Fin K) (t : ℕ) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ m t ω < sourceEmpiricalMean δ pred X₁ X₂ j t ω ↔
      (sourceCount δ m t ω = 0 ∧ 0 < sourceCount δ j t ω) ∨
        (0 < sourceCount δ m t ω ∧ 0 < sourceCount δ j t ω ∧
          (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
            (sourceCount δ m t ω : ℝ) <
          (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
            (sourceCount δ j t ω : ℝ)) := by
  rw [sourceEmpiricalMean_def, sourceEmpiricalMean_def]
  split_ifs with hm hj hj
  · simp [hm, hj]
  · have hj_pos : 0 < sourceCount δ j t ω := Nat.pos_of_ne_zero hj
    simp [hm, hj_pos, WithBot.bot_lt_coe]
  · simp [hm, hj]
  · have hm_pos : 0 < sourceCount δ m t ω := Nat.pos_of_ne_zero hm
    have hj_pos : 0 < sourceCount δ j t ω := Nat.pos_of_ne_zero hj
    simp [hm, hm_pos, hj_pos]

private lemma measurable_sourceSumDiff [MeasurableSpace 𝒳] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) {𝒢 : Set (𝒳 → ℝ)}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred) (k : Fin K) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦
      (∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) /
        (sourceCount δ k t ω : ℝ)) := by
  have hnum : Measurable[ℱ t] (fun ω ↦
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) :=
    Finset.measurable_sum _ fun s hs ↦
      Measurable.ite
        ((ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))) _
          (hSrc.measurableSet_selection s k))
        ((measurable_roundDiff hSrc hpred s k).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))) le_rfl)
        measurable_const
  have hden : Measurable[ℱ t] (fun ω ↦ (sourceCount δ k t ω : ℝ)) :=
    measurable_from_top.comp (measurable_sourceCount hSrc k t)
  exact hnum.div hden

lemma measurableSet_sourceEmpiricalMean_le [MeasurableSpace 𝒳] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    {𝒢 : Set (𝒳 → ℝ)} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    (m j : Fin K) (t : ℕ) :
    MeasurableSet[ℱ t]
      {ω | sourceEmpiricalMean δ pred X₁ X₂ m t ω ≤ sourceEmpiricalMean δ pred X₁ X₂ j t ω} := by
  have heq : {ω | sourceEmpiricalMean δ pred X₁ X₂ m t ω ≤
        sourceEmpiricalMean δ pred X₁ X₂ j t ω} =
      {ω | sourceCount δ m t ω = 0} ∪
        ({ω | 0 < sourceCount δ m t ω} ∩ {ω | 0 < sourceCount δ j t ω} ∩
          ((fun ω ↦
            (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
              (sourceCount δ m t ω : ℝ) -
            (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
              (sourceCount δ j t ω : ℝ)) ⁻¹' Set.Iic 0)) := by
    ext ω; simp [sourceEmpiricalMean_le_iff, and_assoc]
  rw [heq]
  have hm0 : MeasurableSet[ℱ t] {ω | sourceCount δ m t ω = 0} :=
    (measurable_sourceCount hSrc m t) (measurableSet_singleton 0)
  have hm_pos : MeasurableSet[ℱ t] {ω | 0 < sourceCount δ m t ω} := by
    have : {ω | 0 < sourceCount δ m t ω} = {ω | sourceCount δ m t ω = 0}ᶜ := by
      ext ω; simp [Nat.pos_iff_ne_zero]
    exact this ▸ hm0.compl
  have hj0 : MeasurableSet[ℱ t] {ω | sourceCount δ j t ω = 0} :=
    (measurable_sourceCount hSrc j t) (measurableSet_singleton 0)
  have hj_pos : MeasurableSet[ℱ t] {ω | 0 < sourceCount δ j t ω} := by
    have : {ω | 0 < sourceCount δ j t ω} = {ω | sourceCount δ j t ω = 0}ᶜ := by
      ext ω; simp [Nat.pos_iff_ne_zero]
    exact this ▸ hj0.compl
  have hle : MeasurableSet[ℱ t]
      ((fun ω ↦
        (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
          (sourceCount δ m t ω : ℝ) -
        (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
          (sourceCount δ j t ω : ℝ)) ⁻¹' Set.Iic 0) :=
    ((measurable_sourceSumDiff hSrc hpred m t).sub
      (measurable_sourceSumDiff hSrc hpred j t)) measurableSet_Iic
  exact hm0.union ((hm_pos.inter hj_pos).inter hle)

lemma measurableSet_sourceEmpiricalMean_lt [MeasurableSpace 𝒳] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    {𝒢 : Set (𝒳 → ℝ)} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    (m j : Fin K) (t : ℕ) :
    MeasurableSet[ℱ t]
      {ω | sourceEmpiricalMean δ pred X₁ X₂ m t ω < sourceEmpiricalMean δ pred X₁ X₂ j t ω} := by
  have heq : {ω | sourceEmpiricalMean δ pred X₁ X₂ m t ω <
        sourceEmpiricalMean δ pred X₁ X₂ j t ω} =
      ({ω | sourceCount δ m t ω = 0} ∩ {ω | 0 < sourceCount δ j t ω}) ∪
        ({ω | 0 < sourceCount δ m t ω} ∩ {ω | 0 < sourceCount δ j t ω} ∩
          ((fun ω ↦
            (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
              (sourceCount δ m t ω : ℝ) -
            (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
              (sourceCount δ j t ω : ℝ)) ⁻¹' Set.Iio 0)) := by
    ext ω; simp [sourceEmpiricalMean_lt_iff, and_assoc]
  rw [heq]
  have hm0 : MeasurableSet[ℱ t] {ω | sourceCount δ m t ω = 0} :=
    (measurable_sourceCount hSrc m t) (measurableSet_singleton 0)
  have hj0 : MeasurableSet[ℱ t] {ω | sourceCount δ j t ω = 0} :=
    (measurable_sourceCount hSrc j t) (measurableSet_singleton 0)
  have hm_pos : MeasurableSet[ℱ t] {ω | 0 < sourceCount δ m t ω} := by
    have : {ω | 0 < sourceCount δ m t ω} = {ω | sourceCount δ m t ω = 0}ᶜ := by
      ext ω; simp [Nat.pos_iff_ne_zero]
    exact this ▸ hm0.compl
  have hj_pos : MeasurableSet[ℱ t] {ω | 0 < sourceCount δ j t ω} := by
    have : {ω | 0 < sourceCount δ j t ω} = {ω | sourceCount δ j t ω = 0}ᶜ := by
      ext ω; simp [Nat.pos_iff_ne_zero]
    exact this ▸ hj0.compl
  have hlt : MeasurableSet[ℱ t]
      ((fun ω ↦
        (∑ s ∈ Finset.range t, if δ s ω = m then roundDiff pred X₁ X₂ s m ω else 0) /
          (sourceCount δ m t ω : ℝ) -
        (∑ s ∈ Finset.range t, if δ s ω = j then roundDiff pred X₁ X₂ s j ω else 0) /
          (sourceCount δ j t ω : ℝ)) ⁻¹' Set.Iio 0) :=
    ((measurable_sourceSumDiff hSrc hpred m t).sub
      (measurable_sourceSumDiff hSrc hpred j t)) measurableSet_Iio
  exact (hm0.inter hj_pos).union ((hm_pos.inter hj_pos).inter hlt)

/-- Deterministic tie-broken greedy index `argmax_{k : Fin K} μ̂_{k, s}` (taking the smallest
index attaining the maximum of `sourceEmpiricalMean`). -/
noncomputable def exploitSource [NeZero K] (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (ω : Ω) : Fin K :=
  let M : WithBot ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty
    fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω
  ((Finset.univ : Finset (Fin K)).filter
    fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω = M).min'
      (by
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω)
        exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩)

lemma exploitSource_def [NeZero K] (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (s : ℕ) (ω : Ω) :
    exploitSource δ pred X₁ X₂ s ω =
      let M : WithBot ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty
        fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω
      ((Finset.univ : Finset (Fin K)).filter
        fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω = M).min'
          (by
            obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω)
            exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩) :=
  rfl

lemma sourceEmpiricalMean_le_exploitSource [NeZero K] (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (s : ℕ) (k : Fin K) (ω : Ω) :
    sourceEmpiricalMean δ pred X₁ X₂ k s ω ≤
      sourceEmpiricalMean δ pred X₁ X₂ (exploitSource δ pred X₁ X₂ s ω) s ω := by
  have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin K)).filter
    fun j ↦ sourceEmpiricalMean δ pred X₁ X₂ j s ω =
      (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty
        fun j ↦ sourceEmpiricalMean δ pred X₁ X₂ j s ω)
    (by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ sourceEmpiricalMean δ pred X₁ X₂ j s ω)
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩)
  rw [Finset.mem_filter] at hmem
  change sourceEmpiricalMean δ pred X₁ X₂ k s ω ≤
    sourceEmpiricalMean δ pred X₁ X₂ (exploitSource δ pred X₁ X₂ s ω) s ω
  rw [exploitSource_def, hmem.2]
  exact Finset.le_sup' (fun j ↦ sourceEmpiricalMean δ pred X₁ X₂ j s ω) (Finset.mem_univ k)

lemma exploitSource_eq_iff [NeZero K] (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (s : ℕ) (j : Fin K) (ω : Ω) :
    exploitSource δ pred X₁ X₂ s ω = j ↔
      (∀ m : Fin K, sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤
        sourceEmpiricalMean δ pred X₁ X₂ j s ω) ∧
      (∀ m : Fin K, m < j → sourceEmpiricalMean δ pred X₁ X₂ m s ω <
        sourceEmpiricalMean δ pred X₁ X₂ j s ω) := by
  let M : WithBot ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty
    fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω
  let S : Finset (Fin K) :=
    (Finset.univ : Finset (Fin K)).filter fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω = M
  have hSne : S.Nonempty := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω)
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
  constructor
  · intro heq
    have hjS : j ∈ S := heq ▸ Finset.min'_mem S hSne
    have hjM : sourceEmpiricalMean δ pred X₁ X₂ j s ω = M := (Finset.mem_filter.mp hjS).2
    refine ⟨fun m ↦ hjM ▸ Finset.le_sup' (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω)
      (Finset.mem_univ m), fun m hm ↦ ?_⟩
    have hm_le : sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ M :=
      Finset.le_sup' (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω) (Finset.mem_univ m)
    refine lt_of_le_of_ne (hjM ▸ hm_le) fun hmeq ↦ ?_
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjM ▸ hmeq⟩
    have hle : j ≤ m := heq ▸ Finset.min'_le S m hmS
    exact hm.not_ge hle
  · rintro ⟨hle, hlt⟩
    have hjM : sourceEmpiricalMean δ pred X₁ X₂ j s ω = M :=
      le_antisymm
        (Finset.le_sup' (fun k ↦ sourceEmpiricalMean δ pred X₁ X₂ k s ω) (Finset.mem_univ j))
        (Finset.sup'_le _ _ fun m _ ↦ hle m)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjM⟩
    refine le_antisymm (Finset.min'_le S j hjS) ?_
    refine Finset.le_min' S hSne j fun m hm ↦ ?_
    have hmM : sourceEmpiricalMean δ pred X₁ X₂ m s ω = M := (Finset.mem_filter.mp hm).2
    by_contra hmj
    push Not at hmj
    exact (hlt m hmj).ne (hmM.trans hjM.symm)

lemma exploitSource_eq_of_strict_max [NeZero K] {δ : ℕ → Ω → Fin K}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {s : ℕ} {aStar : Fin K}
    {ω : Ω} (hstrict : ∀ k : Fin K, k ≠ aStar →
      sourceEmpiricalMean δ pred X₁ X₂ k s ω < sourceEmpiricalMean δ pred X₁ X₂ aStar s ω) :
    exploitSource δ pred X₁ X₂ s ω = aStar := by
  rw [exploitSource_eq_iff]
  refine ⟨fun m ↦ ?_, fun m hm ↦ hstrict m hm.ne⟩
  by_cases hma : m = aStar
  · subst hma; exact le_rfl
  · exact (hstrict m hma).le

lemma exploitSource_eq_imp_ge [NeZero K] {δ : ℕ → Ω → Fin K}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {s : ℕ} {k : Fin K} {ω : Ω}
    (heq : exploitSource δ pred X₁ X₂ s ω = k) (m : Fin K) :
    sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω :=
  ((exploitSource_eq_iff δ pred X₁ X₂ s k ω).mp heq).1 m

lemma measurable_exploitSource [NeZero K] [MeasurableSpace 𝒳] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    {𝒢 : Set (𝒳 → ℝ)} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    (s : ℕ) :
    Measurable[ℱ s] (exploitSource δ pred X₁ X₂ s) := by
  intro U _
  have hU : exploitSource δ pred X₁ X₂ s ⁻¹' U =
      ⋃ j ∈ U, exploitSource δ pred X₁ X₂ s ⁻¹' {j} := by
    ext ω; simp
  rw [hU]
  refine MeasurableSet.biUnion (Set.toFinite U).countable fun j _ ↦ ?_
  have heq : exploitSource δ pred X₁ X₂ s ⁻¹' {j} =
      (⋂ m : Fin K, {ω | sourceEmpiricalMean δ pred X₁ X₂ m s ω ≤
          sourceEmpiricalMean δ pred X₁ X₂ j s ω}) ∩
        (⋂ m : Fin K, if m < j then {ω | sourceEmpiricalMean δ pred X₁ X₂ m s ω <
          sourceEmpiricalMean δ pred X₁ X₂ j s ω} else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, exploitSource_eq_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hle, hlt⟩
      refine ⟨hle, fun m ↦ ?_⟩
      split_ifs with hm
      · exact hlt m hm
      · trivial
    · rintro ⟨hle, hlt⟩
      refine ⟨hle, fun m hm ↦ ?_⟩
      simpa only [hm, ↓reduceIte, Set.mem_ofPred_eq] using hlt m
  rw [heq]
  refine (MeasurableSet.iInter fun m ↦
      measurableSet_sourceEmpiricalMean_le hSrc hpred m j s).inter
    (MeasurableSet.iInter fun m ↦ ?_)
  split_ifs
  · exact measurableSet_sourceEmpiricalMean_lt hSrc hpred m j s
  · exact MeasurableSet.univ

/-- Cumulative individual regret `R^{(k)}_t` of prediction strategy `pred` on source `k` through
`t` rounds (`0`-indexed `0..t-1`). -/
noncomputable def indivRegret (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (k : Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun g : 𝒳 → ℝ ↦
    (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) '' 𝒢)

lemma indivRegret_def (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (k : Fin K) (t : ℕ) (ω : Ω) :
    indivRegret 𝒢 δ pred X₁ X₂ k t ω =
      sSup ((fun g : 𝒳 → ℝ ↦
        (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
          ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) '' 𝒢) :=
  rfl

lemma indivRegret_zero {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : 𝒢.Nonempty) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (ω : Ω) :
    indivRegret 𝒢 δ pred X₁ X₂ k 0 ω = 0 := by
  obtain ⟨g₀, hg₀⟩ := h𝒢
  have himg : ((fun g : 𝒳 → ℝ ↦
      (∑ s ∈ Finset.range 0, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
        ∑ s ∈ Finset.range 0, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) '' 𝒢) =
      {0} := by
    ext y
    simp only [Finset.range_zero, Finset.sum_empty, sub_self, Set.mem_image,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨g₀, hg₀, h.symm⟩⟩
  rw [indivRegret_def, himg, csSup_singleton]

lemma bddAbove_indivRegret [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) :
    BddAbove ((fun g : 𝒳 → ℝ ↦
      (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
        ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) '' 𝒢) := by
  refine ⟨2 * (sourceCount δ k t ω : ℝ), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h1 : (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) ≤
      (sourceCount δ k t ω : ℝ) := by
    rw [sourceCount_def, Nat.cast_sum]
    push_cast
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact (le_abs_self _).trans (h𝒢.abs_sub_le_one hg (X₁ s k ω) (X₂ s k ω))
    · simp
  have h2 : -(sourceCount δ k t ω : ℝ) ≤
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
    rw [sourceCount_def, Nat.cast_sum, ← Finset.sum_neg_distrib]
    push_cast
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · have := (abs_le.mp (abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω)).1
      simpa using this
    · simp
  linarith

lemma sub_sum_le_indivRegret [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) :
    (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
      (∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) ≤
      indivRegret 𝒢 δ pred X₁ X₂ k t ω :=
  le_csSup (bddAbove_indivRegret h𝒢 δ hpred X₁ X₂ k t ω) ⟨g, hg, rfl⟩

lemma sum_sub_indivRegret_le_roundDiff [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ} {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) :
    (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) -
      indivRegret 𝒢 δ pred X₁ X₂ k t ω ≤
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
  linarith [sub_sum_le_indivRegret h𝒢 δ hpred X₁ X₂ k t ω hg]

lemma indivRegret_le_two_mul_sourceCount [MeasurableSpace 𝒳] {ℱ : Filtration ℕ mΩ}
    {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) (δ : ℕ → Ω → Fin K)
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (k : Fin K) (t : ℕ) (ω : Ω) :
    indivRegret 𝒢 δ pred X₁ X₂ k t ω ≤ 2 * (sourceCount δ k t ω : ℝ) := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  refine csSup_le ⟨_, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  have h1 : (∑ s ∈ Finset.range t, if δ s ω = k then g (X₁ s k ω) - g (X₂ s k ω) else 0) ≤
      (sourceCount δ k t ω : ℝ) := by
    rw [sourceCount_def, Nat.cast_sum]
    push_cast
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact (le_abs_self _).trans (h𝒢.abs_sub_le_one hg (X₁ s k ω) (X₂ s k ω))
    · simp
  have h2 : -(sourceCount δ k t ω : ℝ) ≤
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
    rw [sourceCount_def, Nat.cast_sum, ← Finset.sum_neg_distrib]
    push_cast
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · have := (abs_le.mp (abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω)).1
      simpa using this
    · simp
  linarith

/-- Vanishing exploration rate `ε(s + 1) = min 1 (C / (s + 1))` at `0`-indexed round `s`. -/
noncomputable def exploreRate (C : ℝ) (s : ℕ) : ℝ :=
  min 1 (C / ((s : ℝ) + 1))

lemma exploreRate_def (C : ℝ) (s : ℕ) : exploreRate C s = min 1 (C / ((s : ℝ) + 1)) :=
  rfl

lemma exploreRate_nonneg {C : ℝ} (hC : 0 ≤ C) (s : ℕ) : 0 ≤ exploreRate C s :=
  le_min zero_le_one (div_nonneg hC (by positivity))

lemma exploreRate_le_one (C : ℝ) (s : ℕ) : exploreRate C s ≤ 1 :=
  min_le_left _ _

lemma exploreRate_le_div (C : ℝ) (s : ℕ) : exploreRate C s ≤ C / ((s : ℝ) + 1) :=
  min_le_right _ _

lemma exploreRate_eq_one_of_le {C : ℝ} {s : ℕ} (hs : (s : ℝ) + 1 ≤ C) :
    exploreRate C s = 1 := by
  rw [exploreRate_def, min_eq_left]
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma exploreRate_eq_div_of_le {C : ℝ} {s : ℕ} (hs : C ≤ (s : ℝ) + 1) :
    exploreRate C s = C / ((s : ℝ) + 1) := by
  rw [exploreRate_def, min_eq_right]
  exact (div_le_one (by positivity)).mpr hs

/-- Proposed exploration constant `C = K(c₁ + 40K) + 4K√(5K(c₁ + 20K))` with `c₁ = 2560 / L ^ 2`.
-/
noncomputable def proposedExploreConst (K : ℕ) (L : ℝ) : ℝ :=
  let c₁ : ℝ := 2560 / L ^ 2
  (K : ℝ) * (c₁ + 40 * (K : ℝ)) + 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁ + 20 * (K : ℝ)))

lemma proposedExploreConst_def (K : ℕ) (L : ℝ) :
    proposedExploreConst K L =
      (K : ℝ) * (2560 / L ^ 2 + 40 * (K : ℝ)) +
        4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (2560 / L ^ 2 + 20 * (K : ℝ))) :=
  rfl

theorem proposedExploreConst_ge {K : ℕ} (hK : 2 ≤ K) {L c₁ C : ℝ} (hL : 0 < L)
    (hc₁ : c₁ ≤ 2560 / L ^ 2) (hC : proposedExploreConst K L ≤ C) :
    (K : ℝ) * c₁ < C ∧ 2 < C ∧ 80 * C ≤ (C / K - c₁) ^ 2 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  let c₁₀ : ℝ := 2560 / L ^ 2
  let C₀ : ℝ := proposedExploreConst K L
  have hc₁₀_pos : 0 < c₁₀ := by dsimp only [c₁₀]; positivity
  have hc₀_pos : 0 < C₀ := by
    dsimp only [C₀]; rw [proposedExploreConst_def]; positivity
  have hKc₁₀ : (K : ℝ) * c₁₀ + 80 ≤ C₀ := by
    dsimp only [C₀]; rw [proposedExploreConst_def]
    have h40 : 160 ≤ 40 * (K : ℝ) ^ 2 := by nlinarith
    have hsqrt_nn : 0 ≤ 4 * (K : ℝ) * Real.sqrt (5 * (K : ℝ) * (c₁₀ + 20 * (K : ℝ))) := by
      positivity
    nlinarith
  have hKc₁ : (K : ℝ) * c₁ < C := by
    have : (K : ℝ) * c₁ ≤ (K : ℝ) * c₁₀ := mul_le_mul_of_nonneg_left hc₁ hK_pos.le
    linarith
  have h2C : 2 < C := by
    have : 0 ≤ (K : ℝ) * c₁₀ := mul_nonneg hK_pos.le hc₁₀_pos.le
    linarith
  let S : ℝ := Real.sqrt (5 * (K : ℝ) * (c₁₀ + 20 * (K : ℝ)))
  have hC₀_eq : C₀ = (K : ℝ) * (c₁₀ + 40 * (K : ℝ)) + 4 * (K : ℝ) * S := rfl
  have hS_sq : S ^ 2 = 5 * (K : ℝ) * (c₁₀ + 20 * (K : ℝ)) := Real.sq_sqrt (by positivity)
  have hquad₀ : (C₀ / (K : ℝ) - c₁₀) ^ 2 = 80 * C₀ := by
    have hdiv : C₀ / (K : ℝ) - c₁₀ = 40 * (K : ℝ) + 4 * S := by
      rw [hC₀_eq]
      field_simp [hK_pos.ne']
      ring
    rw [hdiv, hC₀_eq]
    linear_combination 16 * hS_sq
  let d : ℝ := C - C₀
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hC
  have hX₀ : 40 * (K : ℝ) ≤ C₀ / (K : ℝ) - c₁₀ := by
    have hdiv : C₀ / (K : ℝ) - c₁₀ = 40 * (K : ℝ) + 4 * S := by
      rw [hC₀_eq]
      field_simp [hK_pos.ne']
      ring
    rw [hdiv]
    linarith [Real.sqrt_nonneg (5 * (K : ℝ) * (c₁₀ + 20 * (K : ℝ)))]
  have hX_mono : C₀ / (K : ℝ) - c₁₀ ≤ C / (K : ℝ) - c₁ := by
    have h1 : C₀ / (K : ℝ) ≤ C / (K : ℝ) := div_le_div_of_nonneg_right hC hK_pos.le
    linarith
  have h80_d : 80 * d ≤ 2 * (C₀ / (K : ℝ) - c₁₀) * (d / (K : ℝ)) + (d / (K : ℝ)) ^ 2 := by
    have hK1 : 0 ≤ 2 * (C₀ / (K : ℝ) - c₁₀) / (K : ℝ) - 80 := by
      rw [sub_nonneg, le_div_iff₀ hK_pos]; linarith
    have hmul : (2 * (C₀ / (K : ℝ) - c₁₀) / (K : ℝ) - 80) * d ≥ 0 := mul_nonneg hK1 hd_nn
    have hrew : (2 * (C₀ / (K : ℝ) - c₁₀) / (K : ℝ) - 80) * d =
        2 * (C₀ / (K : ℝ) - c₁₀) * (d / (K : ℝ)) - 80 * d := by
      field_simp [hK_pos.ne']
    nlinarith [sq_nonneg (d / (K : ℝ))]
  have hC_decomp : C / (K : ℝ) - c₁ = (C₀ / (K : ℝ) - c₁₀) + d / (K : ℝ) + (c₁₀ - c₁) := by
    dsimp only [d]; field_simp [hK_pos.ne']; ring
  have hC₀_diff_nn : 0 ≤ C₀ / (K : ℝ) - c₁₀ + d / (K : ℝ) :=
    add_nonneg (by linarith) (div_nonneg hd_nn hK_pos.le)
  have hc₁_diff_nn : 0 ≤ c₁₀ - c₁ := sub_nonneg.mpr hc₁
  have hsq : (C₀ / (K : ℝ) - c₁₀ + d / (K : ℝ)) ^ 2 ≤ (C / (K : ℝ) - c₁) ^ 2 := by
    rw [hC_decomp]
    nlinarith
  have hbound : 80 * C ≤ (C₀ / (K : ℝ) - c₁₀ + d / (K : ℝ)) ^ 2 := by
    have hC_eq : C = C₀ + d := by dsimp only [d]; ring
    rw [hC_eq, add_sq, hquad₀]
    linarith
  exact ⟨hKc₁, h2C, hbound.trans hsq⟩

/-- Active vanishing `ε(t)`-greedy source selection policy with constant `C`:
at each round `s`, conditionally on `ℱ s`, `δ s` selects `exploitSource ... s` with probability
`1 - exploreRate C s` and otherwise samples uniformly from `Fin K`. -/
def IsVanishingGreedyPolicy [NeZero K] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (C : ℝ) : Prop :=
  ∀ s k,
    P[{ω | δ s ω = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] =ᵐ[P] fun ω ↦
      (1 - exploreRate C s) * (if exploitSource δ pred X₁ X₂ s ω = k then (1 : ℝ) else 0) +
        exploreRate C s / (K : ℝ)

lemma isVanishingGreedyPolicy_def [NeZero K] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳)
    (C : ℝ) :
    IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C =
      ∀ s k,
        P[{ω | δ s ω = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] =ᵐ[P] fun ω ↦
          (1 - exploreRate C s) * (if exploitSource δ pred X₁ X₂ s ω = k then (1 : ℝ) else 0) +
            exploreRate C s / (K : ℝ) :=
  rfl

lemma IsVanishingGreedyPolicy.condExp_selection_ge_explore_div [NeZero K]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {δ : ℕ → Ω → Fin K}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) (s : ℕ) (k : Fin K) :
    (fun _ ↦ exploreRate C s / (K : ℝ)) ≤ᵐ[P]
      P[{ω | δ s ω = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] := by
  filter_upwards [hPol s k] with ω hω
  rw [hω]
  have h1e : 0 ≤ 1 - exploreRate C s := sub_nonneg.mpr (exploreRate_le_one C s)
  have hind : 0 ≤ if exploitSource δ pred X₁ X₂ s ω = k then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  linarith [mul_nonneg h1e hind]

lemma IsVanishingGreedyPolicy.condExp_selection_mul_sub_le [NeZero K]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {δ : ℕ → Ω → Fin K}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) (hK : 2 ≤ K) (hC : 0 ≤ C)
    (s : ℕ) (k : Fin K) :
    (fun ω ↦
      P[{ω' | δ s ω' = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω *
        (1 - P[{ω' | δ s ω' = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω)) ≤ᵐ[P]
      fun _ ↦ ((K : ℝ) - 1) / (K : ℝ) * exploreRate C s := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  filter_upwards [hPol s k] with ω hω
  rw [hω]
  set p : ℝ :=
    (1 - exploreRate C s) * (if exploitSource δ pred X₁ X₂ s ω = k then (1 : ℝ) else 0) +
      exploreRate C s / (K : ℝ)
  have he_nn : 0 ≤ exploreRate C s := exploreRate_nonneg hC s
  have he_le : exploreRate C s ≤ 1 := exploreRate_le_one C s
  have h1e : 0 ≤ 1 - exploreRate C s := sub_nonneg.mpr he_le
  by_cases hex : exploitSource δ pred X₁ X₂ s ω = k
  · have hp_eq : p = 1 - ((K : ℝ) - 1) / (K : ℝ) * exploreRate C s := by
      dsimp only [p]; simp only [hex, ↓reduceIte, mul_one]; field_simp [hK_pos.ne']; ring
    have hKm1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
    have hp_le1 : p ≤ 1 := by
      rw [hp_eq]; linarith [mul_nonneg (div_nonneg hKm1_nn hK_pos.le) he_nn]
    have hp_nn : 0 ≤ p := by
      dsimp only [p]; simp only [hex, ↓reduceIte, mul_one]
      exact add_nonneg h1e (div_nonneg he_nn hK_pos.le)
    have h1p : 1 - p = ((K : ℝ) - 1) / (K : ℝ) * exploreRate C s := by linarith
    calc p * (1 - p) ≤ 1 * (1 - p) := mul_le_mul_of_nonneg_right hp_le1 (by linarith)
      _ = ((K : ℝ) - 1) / (K : ℝ) * exploreRate C s := by rw [one_mul, h1p]
  · have hp_eq : p = exploreRate C s / (K : ℝ) := by
      dsimp only [p]; simp only [hex, ↓reduceIte, mul_zero, zero_add]
    have hp_le1 : p ≤ 1 := by
      rw [hp_eq]; exact (div_le_one hK_pos).mpr (he_le.trans (by linarith))
    have hp_nn : 0 ≤ p := by rw [hp_eq]; positivity
    have h1p : 1 - p ≤ 1 := by linarith
    calc p * (1 - p) ≤ p * 1 := mul_le_mul_of_nonneg_left h1p hp_nn
      _ = (1 : ℝ) / (K : ℝ) * exploreRate C s := by rw [mul_one, hp_eq]; ring
      _ ≤ ((K : ℝ) - 1) / (K : ℝ) * exploreRate C s := by
          gcongr; linarith

end StoppingAndPolicy

end Papers.arxiv_2512_22403

end
