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

public import Papers.arxiv_2512_22403.Policy

import PaperLib.Probability.Martingale.Concentration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freedman Concentration Events and Stopping-Time Failure Bounds

Formalizes the repaired Freedman concentration events (`goodMeanEvent`, `goodSqEvent`,
`goodEvent`), suboptimal-count and regret events (`suboptBoundedEvent`, `regretBoundedEvent`),
tail threshold schedules (`rhsT1`, `rhsT2`, `rhsT3`, `stopThreshT1`–`stopThreshT4`), and
failure-event probability bounds (`measureReal_wealthSmallLinearEvent_le`,
`measureReal_wealthNegSumEvent_le`, `measureReal_wealthSmallQuadEvent_le`) of `arXiv:2512.22403`
(`arXiv_v0.tex`, Section VI-F, Lemmas 9–11 and 13) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22403.suboptBoundedEvent`, `Papers.arxiv_2512_22403.regretBoundedEvent`
- `Papers.arxiv_2512_22403.goodMeanEvent`, `Papers.arxiv_2512_22403.goodSqEvent`,
  `Papers.arxiv_2512_22403.goodEvent`
- `Papers.arxiv_2512_22403.measureReal_goodMeanEvent_compl_le`,
  `Papers.arxiv_2512_22403.measureReal_goodSqEvent_compl_le`,
  `Papers.arxiv_2512_22403.measureReal_goodEvent_ge`
- `Papers.arxiv_2512_22403.stopThreshT1`, `Papers.arxiv_2512_22403.stopThreshT2`,
  `Papers.arxiv_2512_22403.stopThreshT3`, `Papers.arxiv_2512_22403.stopThreshT4`
- `Papers.arxiv_2512_22403.measureReal_wealthSmallLinearEvent_le`,
  `Papers.arxiv_2512_22403.measureReal_wealthNegSumEvent_le`,
  `Papers.arxiv_2512_22403.measureReal_wealthSmallQuadEvent_le`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Lemma 9 (`\label{le:upper_bound_of_p(d_n2)}`), Lemma 10
  (`\label{le:upper_bound_of_p(d_n3)}`), Lemma 11 (`\label{le:upper_bound_of_p(d_n1)}`), and
  Lemma 13 (`\label{le:technical_lemma_for_stopping_time}`).

## Formalization notes

- In Lemma 13 (`\label{le:technical_lemma_for_stopping_time}`), the witness martingale difference
  sums with `-D^{(a*)}_𝒢 * N_{a*,t}` rather than `-D^{(a*)}_𝒢 * t`, has increment bound `2`
  (giving `8 log t / (3t)` in `goodMeanEvent`), and the squared-difference martingale has variance
  bound `γ_{a*}` rather than `γ_{a*}^2` (giving `√γ_{a*} √(4 log t / t) + 4 log t / (3t)` in
  `goodSqEvent`). Propagating these updates the exploration term in Lemmas 9–11 to
  `2 (K - 1) / √t`, the logarithmic term in `rhsT2`/`rhsT3` to `8 log t / (3t)`, and the
  `log(t/α)/t` coefficient in `rhsT1` from `8` to `11` (see `README.md#formalization-notes` Item 4).
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Concentration, Suboptimal-Count, and Regret Events -/

section Events

variable {Ω 𝒳 : Type*} {K : ℕ}

/-- Event `E_t` that every suboptimal source `k ≠ aStar` is sampled at most `√t` times by `t`. -/
def suboptBoundedEvent (δ : ℕ → Ω → Fin K) (aStar : Fin K) (t : ℕ) : Set Ω :=
  {ω | ∀ k : Fin K, k ≠ aStar → (sourceCount δ k t ω : ℝ) ≤ Real.sqrt t}
lemma suboptBoundedEvent_def (δ : ℕ → Ω → Fin K) (aStar : Fin K) (t : ℕ) :
    suboptBoundedEvent δ aStar t =
      {ω | ∀ k : Fin K, k ≠ aStar → (sourceCount δ k t ω : ℝ) ≤ Real.sqrt t} := (rfl)

/-- Event `E_{t,a*}` that average individual regret on source `aStar` through `t` is `≤ rSeq t`. -/
def regretBoundedEvent (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (rSeq : ℕ → ℝ) (t : ℕ) : Set Ω :=
  {ω | indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) ≤ rSeq t}
lemma regretBoundedEvent_def (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K) (pred : ℕ → Fin K → Ω → 𝒳 → ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (rSeq : ℕ → ℝ) (t : ℕ) :
    regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t =
      {ω | indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) ≤ rSeq t} := (rfl)

variable [MeasurableSpace 𝒳]

/-- Repaired Freedman concentration event `G'_{t,1}` controlling the optimal-source witness sum. -/
def goodMeanEvent (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (gStar : 𝒳 → ℝ) (t : ℕ) : Set Ω :=
  {ω | discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)) -
      supSecMomStd P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log t / t) - 8 * Real.log t / (3 * t) ≤
    (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0)}
lemma goodMeanEvent_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (gStar : 𝒳 → ℝ) (t : ℕ) :
    goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t =
      {ω | discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)) -
          supSecMomStd P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log t / t) -
          8 * Real.log t / (3 * t) ≤
        (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
          (if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0)} := (rfl)

/-- Repaired Freedman concentration event `G'_{t,2}` controlling optimal-source squared diffs. -/
def goodSqEvent (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (t : ℕ) : Set Ω :=
  {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω ^ 2 else 0) ≤
    supSecMomStd P₁ P₂ 𝒢 aStar ^ 2 +
      Real.sqrt (supSqVar P₁ P₂ 𝒢 aStar) * Real.sqrt (4 * Real.log t / t) +
      4 * Real.log t / (3 * t)}
lemma goodSqEvent_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (t : ℕ) :
    goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t =
      {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
          (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω ^ 2 else 0) ≤
        supSecMomStd P₁ P₂ 𝒢 aStar ^ 2 +
          Real.sqrt (supSqVar P₁ P₂ 𝒢 aStar) * Real.sqrt (4 * Real.log t / t) +
          4 * Real.log t / (3 * t)} := (rfl)

/-- Joint Freedman concentration event `G'_t = G'_{t,1} ∩ G'_{t,2}`. -/
def goodEvent (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (gStar : 𝒳 → ℝ)
    (t : ℕ) : Set Ω :=
  goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t ∩ goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t
lemma goodEvent_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (δ : ℕ → Ω → Fin K)
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (aStar : Fin K) (gStar : 𝒳 → ℝ)
    (t : ℕ) : goodEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar gStar t =
    goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t ∩
      goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t := (rfl)

lemma measurableSet_suboptBoundedEvent {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (aStar : Fin K) (t : ℕ) : MeasurableSet[ℱ t] (suboptBoundedEvent δ aStar t) := by
  rw [show suboptBoundedEvent δ aStar t = ⋂ k : Fin K,
    if k ≠ aStar then {ω | (sourceCount δ k t ω : ℝ) ≤ Real.sqrt t} else univ by
      ext ω; simp [suboptBoundedEvent_def]]
  refine MeasurableSet.iInter fun k ↦ ?_; split_ifs
  · exact measurableSet_le (measurable_from_top.comp (measurable_sourceCount hSrc k t))
      measurable_const
  · exact MeasurableSet.univ

lemma measurableSet_goodEvent {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)} {δ : ℕ → Ω → Fin K}
    {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (h𝒢 : IsBoundedTestClass 𝒢)
    (hpred : IsPredStrategy ℱ 𝒢 pred) {aStar : Fin K} {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (t : ℕ) :
    MeasurableSet (goodEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar gStar t) := by
  rw [goodEvent_def, goodMeanEvent_def, goodSqEvent_def]
  have hcnt : Measurable (fun ω ↦ (sourceCount δ aStar t ω : ℝ)) :=
    measurable_from_top.comp ((measurable_sourceCount hSrc aStar t).mono (ℱ.le t) le_rfl)
  refine (measurableSet_le (((measurable_const.mul (hcnt.div measurable_const)).sub
    measurable_const).sub measurable_const) (measurable_const.mul (Finset.measurable_sum _
      fun s _ ↦ Measurable.ite (ℱ.le (s + 1) _ (hSrc.measurableSet_selection s aStar))
        (((h𝒢.measurable_of_mem hgStar.1).comp ((hSrc.measurable_sample₁ s aStar).mono (ℱ.le _)
          le_rfl)).sub ((h𝒢.measurable_of_mem hgStar.1).comp
          ((hSrc.measurable_sample₂ s aStar).mono (ℱ.le _) le_rfl))) measurable_const))).inter
    (measurableSet_le (measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
      Measurable.ite (ℱ.le (s + 1) _ (hSrc.measurableSet_selection s aStar))
        (((measurable_roundDiff hSrc hpred s aStar).mono (ℱ.le _) le_rfl).pow_const 2)
        measurable_const)) measurable_const)

end Events

/-! ### Freedman Concentration Bounds for `G'_{t,1}`, `G'_{t,2}`, and `G'_t` -/

section FreedmanGoodEvents

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳}
  {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {𝒢 : Set (𝒳 → ℝ)}
  {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {aStar : Fin K} {gStar : 𝒳 → ℝ}

private lemma measureReal_indicator_sum_gt_le_inv_sq [IsProbabilityMeasure P]
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {F : ℕ → Ω → 𝒳 × 𝒳 → ℝ}
    (hF_m : ∀ r, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ r).prod (m𝒳.prod m𝒳)) _ (F r).uncurry)
    {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (hF_bdd : ∀ r ω p, |F r ω p| ≤ b)
    (hF_mean : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ∂((P₁ aStar).prod (P₂ aStar)) = 0)
    (hF_var : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ^ 2 ∂((P₁ aStar).prod (P₂ aStar)) ≤ s ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    P.real {ω | (t : ℝ) * (s * Real.sqrt (4 * Real.log t / t) + 4 * b * Real.log t / (3 * t)) <
        ∑ r ∈ Finset.range t, if δ r ω = aStar then F r ω (X₁ r aStar ω, X₂ r aStar ω) else 0} ≤
      1 / (t : ℝ) ^ 2 := by
  by_cases ht1 : t = 1
  · subst ht1; simpa only [Nat.cast_one, one_pow, div_one] using
      (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := P))
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_pos : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  let δt : ℝ := s * Real.sqrt (4 * Real.log t / t) + 4 * b * Real.log t / (3 * t)
  let ε : ℝ := (t : ℝ) * δt
  have hε_pos : 0 < ε := by dsimp only [ε, δt]; positivity
  let d : ℕ → Ω → ℝ := fun r ↦
    {ω | δ r ω = aStar}.indicator fun ω ↦ F r ω (X₁ r aStar ω, X₂ r aStar ω)
  have hsm : ∀ r, StronglyMeasurable[ℱ (r + 1)] (d r) := fun r ↦
    (Measurable.stronglyMeasurable ((hF_m r).comp (@Measurable.prodMk Ω (ℱ (r + 1)) Ω (𝒳 × 𝒳)
      (ℱ r) (m𝒳.prod m𝒳) id _ (fun U hU ↦ ℱ.mono (Nat.le_succ r) U hU)
      (hSrc.measurable_pair r aStar)))).indicator (hSrc.measurableSet_selection r aStar)
  have habs : ∀ r ω, |d r ω| ≤ b := fun r ω ↦ by
    dsimp only [d]; rw [Set.indicator_apply]; split_ifs
    · exact hF_bdd r ω _
    · simpa only [abs_zero] using hb.le
  have hd_L2 : ∀ r, MemLp (d r) 2 P := fun r ↦
    MemLp.of_bound ((hsm r).mono (ℱ.le (r + 1))).aestronglyMeasurable b
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using habs r ω)
  have hce0 : ∀ r, P[d r | ℱ r] =ᵐ[P] 0 := fun r ↦ by
    filter_upwards [hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ r aStar (hF_m r) (hF_bdd r)]
      with ω hω using by simpa only [hF_mean r ω, mul_zero, Pi.zero_apply] using hω
  have hvar : ∀ r, P[fun ω ↦ d r ω ^ 2 | ℱ r] ≤ᵐ[P] fun _ ↦ s ^ 2 := fun r ↦ by
    rw [show (fun ω ↦ d r ω ^ 2) = {ω | δ r ω = aStar}.indicator
      (fun ω ↦ F r ω (X₁ r aStar ω, X₂ r aStar ω) ^ 2) by
        ext ω; by_cases hω : δ r ω = aStar <;> simp [d, hω]]
    have hp1 : P[{ω | δ r ω = aStar}.indicator (fun _ ↦ (1 : ℝ)) | ℱ r] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have hce : P[{ω | δ r ω = aStar}.indicator (fun _ ↦ (1 : ℝ)) | ℱ r] ≤ᵐ[P]
          P[fun _ ↦ (1 : ℝ) | ℱ r] := condExp_mono
        ((integrable_const (1 : ℝ)).indicator
          (ℱ.le (r + 1) _ (hSrc.measurableSet_selection r aStar)))
        (integrable_const 1) (ae_of_all _ fun ω ↦ by by_cases hω : δ r ω = aStar <;> simp [hω])
      rwa [condExp_const (ℱ.le r) (1 : ℝ)] at hce
    have hdis := hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ r aStar
      (F := fun ω p ↦ F r ω p ^ 2) ((hF_m r).pow_const 2) (fun ω p ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd r ω p) 2)
    filter_upwards [hdis, hp1] with ω hω h1
    rw [hω]; exact (mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (by linarith [hF_var r ω])
  let M : ℕ → Ω → ℝ := fun m ↦ ∑ r ∈ Finset.range (min m t), d r
  have hM_succ : ∀ m, M (m + 1) = if m < t then M m + d m else M m := fun m ↦ by
    dsimp only [M]; split_ifs with hm
    · rw [min_eq_left (Nat.succ_le_of_lt hm), min_eq_left hm.le, Finset.sum_range_succ]
    · have hge := not_lt.mp hm; rw [min_eq_right (hge.trans (Nat.le_succ m)), min_eq_right hge]
  have hadp : StronglyAdapted ℱ M := fun m ↦ Finset.stronglyMeasurable_sum _ fun r hr ↦
    (hsm r).mono (ℱ.mono (Nat.succ_le_of_lt ((Finset.mem_range.mp hr).trans_le (min_le_left m t))))
  have hL2 : ∀ m, MemLp (M m) 2 P := fun m ↦ by
    induction m with
    | zero => simp [M]
    | succ k ih => rw [hM_succ k]; split_ifs with hk; exacts [ih.add (hd_L2 k), ih]
  have hintM : ∀ m, Integrable (M m) P := fun m ↦ (hL2 m).integrable one_le_two
  have hsup : Supermartingale M ℱ P := supermartingale_nat hadp hintM fun k ↦ by
    rw [hM_succ k]; split_ifs with hk
    · filter_upwards [condExp_add (hintM k) ((hd_L2 k).integrable one_le_two) (ℱ k), hce0 k] with
        ω ha h0
      rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintM k)]
      simp only [Pi.zero_apply] at h0; linarith
    · rw [condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintM k)]
  have hQV : ∀ᵐ ω ∂P, predictableQuadVariation M ℱ P t ω ≤ (t : ℝ) * s ^ 2 := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range t,
        P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ s ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
        rw [show (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = fun ω' ↦ d k ω' ^ 2 from by
          ext ω'; rw [hM_succ k]; simp only [Finset.mem_range.mp hk, ↓reduceIte,
            Pi.add_apply, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]]; exact hvar k
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_def]; exact (Finset.sum_le_sum hω).trans_eq (by simp)
  have hden0 : 0 < 2 * ((t : ℝ) * s ^ 2 + b * ε / 3) := by positivity
  have hfr : P.real {ω | ε < ∑ r ∈ Finset.range t, d r ω} ≤
      Real.exp (-ε ^ 2 / (2 * ((t : ℝ) * s ^ 2 + b * ε / 3))) := by
    let g : ℝ → ℝ := fun η ↦ Real.exp (-ε ^ 2 / (2 * ((t : ℝ) * s ^ 2 + η + b * ε / 3)))
    have hcont : ContinuousAt g 0 := Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).add continuousAt_const))
        (by simpa only [add_zero] using hden0.ne'))
    have hbd : ∀ᶠ η : ℝ in 𝓝[>] 0, P.real {ω | ε < ∑ r ∈ Finset.range t, d r ω} ≤ g η :=
      eventually_nhdsWithin_of_forall fun η hη ↦ by
        have hη_pos : 0 < η := hη
        have hsub_ae : ({ω | ε < ∑ r ∈ Finset.range t, d r ω} : Set Ω) ≤ᵐ[P]
            {ω | ∃ n : ℕ, ε ≤ M n ω ∧
              predictableQuadVariation M ℱ P n ω ≤ (t : ℝ) * s ^ 2 + η} := by
          filter_upwards [hQV] with ω hω hA using
            ⟨t, by simpa [M, Finset.sum_apply] using hA.le, by linarith⟩
        exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans
          (hsup.measureReal_exists_ge_and_predictableQuadVariation_le
            (ae_of_all _ fun ω ↦ by simp [M]) hL2 hb.le
            (fun k ↦ ae_of_all _ fun ω ↦ by
              rw [hM_succ k]; split_ifs
              · simpa only [Pi.add_apply, add_sub_cancel_left] using
                  (le_abs_self _).trans (habs k ω)
              · simpa only [sub_self] using hb.le) hε_pos.le (by positivity))
    simpa only [g, add_zero] using ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hbd
  rw [show {ω | (t : ℝ) * (s * Real.sqrt (4 * Real.log t / t) + 4 * b * Real.log t / (3 * t)) <
      ∑ r ∈ Finset.range t, if δ r ω = aStar then F r ω (X₁ r aStar ω, X₂ r aStar ω) else 0} =
      {ω | ε < ∑ r ∈ Finset.range t, d r ω} by ext ω; simp [d, ε, δt, Set.indicator_apply]]
  refine hfr.trans ?_
  set u : ℝ := 2 * Real.log t / t
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hquad : 2 * u * (s ^ 2 + b * δt / 3) ≤ δt ^ 2 := by
    rw [show δt = s * Real.sqrt (2 * u) + (2 * b / 3) * u by
      dsimp only [δt, u]; rw [show 4 * Real.log t / t = 2 * (2 * Real.log t / t) by ring]; ring]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * u),
      show 0 ≤ (2 * b / 3) * u * s * Real.sqrt (2 * u) by positivity]
  have hfrac : 2 * Real.log t ≤ ε ^ 2 / (2 * ((t : ℝ) * s ^ 2 + b * ε / 3)) := by
    rw [le_div_iff₀ hden0,
      show (2 : ℝ) * Real.log t = (t : ℝ) * u by dsimp only [u]; field_simp [ht_pos.ne'],
      show (t : ℝ) * u * (2 * ((t : ℝ) * s ^ 2 + b * ε / 3)) =
        (t : ℝ) ^ 2 * (2 * u * (s ^ 2 + b * δt / 3)) by dsimp only [ε]; ring,
      show ε ^ 2 = (t : ℝ) ^ 2 * δt ^ 2 by dsimp only [ε]; ring]
    exact mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
  calc Real.exp (-ε ^ 2 / (2 * ((t : ℝ) * s ^ 2 + b * ε / 3)))
      ≤ Real.exp (-(2 * Real.log t)) := by rw [Real.exp_le_exp, neg_div]; linarith
    _ = 1 / (t : ℝ) ^ 2 := by
        rw [Real.exp_neg, show 2 * Real.log t = Real.log ((t : ℝ) ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos ht_pos 2), one_div]

/-- Freedman tail bound on `(goodMeanEvent ... t)ᶜ`: `P.real (G'_{t,1})ᶜ ≤ 1 / t^2` (`1 ≤ t`). -/
theorem measureReal_goodMeanEvent_compl_le [IsProbabilityMeasure P]
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    {t : ℕ} (ht : 1 ≤ t) :
    P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ ≤ 1 / (t : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure (P₁ aStar) := hP₁ aStar
  have _ : IsProbabilityMeasure (P₂ aStar) := hP₂ aStar
  let Q : Measure (𝒳 × 𝒳) := (P₁ aStar).prod (P₂ aStar)
  let D : ℝ := discrepancy P₁ P₂ 𝒢 aStar
  let F : ℕ → Ω → 𝒳 × 𝒳 → ℝ := fun _ _ p ↦ D - (gStar p.1 - gStar p.2)
  have hg_m : Measurable gStar := h𝒢.measurable_of_mem hgStar.1
  have hF_m : ∀ r, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ r).prod (m𝒳.prod m𝒳)) _ (F r).uncurry :=
    fun r ↦ measurable_const.sub ((hg_m.comp ((@measurable_fst 𝒳 𝒳 m𝒳 m𝒳).comp
      (@measurable_snd Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳)))).sub (hg_m.comp
      ((@measurable_snd 𝒳 𝒳 m𝒳 m𝒳).comp (@measurable_snd Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳)))))
  have hF_bdd : ∀ r ω p, |F r ω p| ≤ 2 := fun _ _ p ↦ (abs_sub D _).trans (by
    have hD := abs_pairMean_le_one hP₁ hP₂ h𝒢 hgStar.1 aStar
    rw [hgStar.2] at hD; linarith [h𝒢.abs_sub_le_one hgStar.1 p.1 p.2])
  have hF_mean : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ∂Q = 0 := fun _ _ ↦ by
    have hint : Integrable (fun p : 𝒳 × 𝒳 ↦ gStar p.1 - gStar p.2) Q :=
      Integrable.of_bound ((hg_m.comp measurable_fst).sub
        (hg_m.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          simpa only [Real.norm_eq_abs] using h𝒢.abs_sub_le_one hgStar.1 p.1 p.2)
    dsimp only [F]; rw [integral_sub (integrable_const D) hint, integral_const, probReal_univ,
      smul_eq_mul, one_mul, ← pairMean_eq_integral_prod hP₁ hP₂ h𝒢 hgStar.1 aStar, hgStar.2,
      sub_self]
  have hF_var : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ^ 2 ∂Q ≤ supSecMomStd P₁ P₂ 𝒢 aStar ^ 2 := fun r ω ↦ by
    rw [show ∫ p : 𝒳 × 𝒳, F r ω p ^ 2 ∂Q = pairVar P₁ P₂ aStar gStar from
      integral_congr_ae (.of_forall fun p ↦ by dsimp only [F, D]; rw [← hgStar.2]; ring),
      supSecMomStd_sq_eq hP₁ hP₂ h𝒢 aStar]
    exact (pairVar_le_pairSecondMoment hP₁ hP₂ h𝒢 hgStar.1 aStar).trans
      (le_csSup (bddAbove_pairSecondMoment hP₁ hP₂ h𝒢 aStar) ⟨gStar, hgStar.1, rfl⟩)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_indicator_sum_gt_le_inv_sq hSrc
    hP₁ hP₂ hF_m (by norm_num) (supSecMomStd_nonneg P₁ P₂ 𝒢 aStar) hF_bdd hF_mean hF_var ht)
  rw [Set.mem_compl_iff, goodMeanEvent_def, Set.mem_ofPred_eq, not_le] at hω
  have hmul := mul_lt_mul_of_pos_left hω ht_pos
  rw [Set.mem_ofPred_eq, show ∑ r ∈ Finset.range t,
      (if δ r ω = aStar then F r ω (X₁ r aStar ω, X₂ r aStar ω) else 0) =
      D * (sourceCount δ aStar t ω : ℝ) - ∑ r ∈ Finset.range t,
        (if δ r ω = aStar then gStar (X₁ r aStar ω) - gStar (X₂ r aStar ω) else 0) by
    rw [sourceCount_def, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [F]; split_ifs <;> simp]
  rw [show (t : ℝ) * ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
      (if δ r ω = aStar then gStar (X₁ r aStar ω) - gStar (X₂ r aStar ω) else 0)) =
      ∑ r ∈ Finset.range t,
        (if δ r ω = aStar then gStar (X₁ r aStar ω) - gStar (X₂ r aStar ω) else 0) by
      field_simp [ht_pos.ne'],
    show (t : ℝ) * (D * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)) -
      supSecMomStd P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log t / t) - 8 * Real.log t / (3 * t)) =
      D * (sourceCount δ aStar t ω : ℝ) - (t : ℝ) * (supSecMomStd P₁ P₂ 𝒢 aStar *
        Real.sqrt (4 * Real.log t / t) + 4 * 2 * Real.log t / (3 * t)) by
      field_simp [ht_pos.ne']; ring] at hmul; linarith

/-- Freedman tail bound on `(goodSqEvent ... t)ᶜ`: `P.real (G'_{t,2})ᶜ ≤ 1 / t^2` (`1 ≤ t`). -/
theorem measureReal_goodSqEvent_compl_le [IsProbabilityMeasure P]
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (aStar : Fin K) {t : ℕ} (ht : 1 ≤ t) :
    P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ ≤ 1 / (t : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure (P₁ aStar) := hP₁ aStar
  have _ : IsProbabilityMeasure (P₂ aStar) := hP₂ aStar
  let Q : Measure (𝒳 × 𝒳) := (P₁ aStar).prod (P₂ aStar)
  let m₂ : ℕ → Ω → ℝ := fun r ω ↦ pairSecondMoment P₁ P₂ aStar (pred r aStar ω)
  let H : ℕ → Ω → 𝒳 × 𝒳 → ℝ := fun r ω p ↦ (pred r aStar ω p.1 - pred r aStar ω p.2) ^ 2
  have hH_m : ∀ r, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ r).prod (m𝒳.prod m𝒳)) _ (H r).uncurry :=
    fun r ↦ (((hpred r aStar).2.comp (@Measurable.prodMk (Ω × (𝒳 × 𝒳)) ((ℱ r).prod (m𝒳.prod m𝒳))
        Ω 𝒳 (ℱ r) m𝒳 Prod.fst (fun q ↦ q.2.1) (@measurable_fst Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳))
        ((@measurable_fst 𝒳 𝒳 m𝒳 m𝒳).comp (@measurable_snd Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳))))).sub
      ((hpred r aStar).2.comp (@Measurable.prodMk (Ω × (𝒳 × 𝒳)) ((ℱ r).prod (m𝒳.prod m𝒳))
        Ω 𝒳 (ℱ r) m𝒳 Prod.fst (fun q ↦ q.2.2) (@measurable_fst Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳))
        ((@measurable_snd 𝒳 𝒳 m𝒳 m𝒳).comp
          (@measurable_snd Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳)))))).pow_const 2
  have hm₂_sm : ∀ r, StronglyMeasurable[ℱ r] (m₂ r) := fun r ↦
    @MeasureTheory.StronglyMeasurable.integral_prod_right Ω (𝒳 × 𝒳) ℝ (ℱ r) (m𝒳.prod m𝒳) Q
      _ _ _ (H r) (@Measurable.stronglyMeasurable (Ω × (𝒳 × 𝒳)) ℝ (H r).uncurry
        ((ℱ r).prod (m𝒳.prod m𝒳)) _ _ _ _ _ (hH_m r))
  let F : ℕ → Ω → 𝒳 × 𝒳 → ℝ := fun r ω p ↦ H r ω p - m₂ r ω
  have hF_m : ∀ r, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ r).prod (m𝒳.prod m𝒳)) _ (F r).uncurry :=
    fun r ↦ (hH_m r).sub
      ((hm₂_sm r).measurable.comp (@measurable_fst Ω (𝒳 × 𝒳) (ℱ r) (m𝒳.prod m𝒳)))
  have hH_Icc : ∀ r ω p, H r ω p ∈ Set.Icc (0 : ℝ) 1 := fun r ω p ↦ ⟨sq_nonneg _, by
    dsimp only [H]; rw [← sq_abs]; simpa only [one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one ((hpred r aStar).1 ω) p.1 p.2) 2⟩
  have hF_bdd : ∀ r ω p, |F r ω p| ≤ 1 := fun r ω p ↦ abs_le.mpr
    ⟨by linarith [(hH_Icc r ω p).1, pairSecondMoment_le_one hP₁ hP₂ h𝒢 ((hpred r aStar).1 ω) aStar],
     by linarith [(hH_Icc r ω p).2,
          pairSecondMoment_nonneg (P₁ := P₁) (P₂ := P₂) aStar (pred r aStar ω)]⟩
  have hF_mean : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ∂Q = 0 := fun r ω ↦ by
    have hH_int : Integrable (H r ω) Q :=
      Integrable.of_bound ((hH_m r).of_uncurry_left.aestronglyMeasurable) 1
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hH_Icc r ω p).1]; exact (hH_Icc r ω p).2)
    dsimp only [F]; rw [integral_sub hH_int (integrable_const (m₂ r ω)), integral_const,
      probReal_univ, smul_eq_mul, one_mul]; exact sub_self _
  have hF_var : ∀ r ω, ∫ p : 𝒳 × 𝒳, F r ω p ^ 2 ∂Q ≤ Real.sqrt (supSqVar P₁ P₂ 𝒢 aStar) ^ 2 :=
    fun r ω ↦ by
      rw [Real.sq_sqrt (supSqVar_nonneg h𝒢 aStar)]
      refine le_csSup ⟨1, ?_⟩ ⟨pred r aStar ω, (hpred r aStar).1 ω, rfl⟩
      rintro _ ⟨g, hg, rfl⟩
      exact (pairSqVar_le_pairSecondMoment hP₁ hP₂ h𝒢 hg aStar).trans
        (pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg aStar)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_indicator_sum_gt_le_inv_sq hSrc
    hP₁ hP₂ hF_m zero_lt_one (Real.sqrt_nonneg _) hF_bdd hF_mean hF_var ht)
  rw [Set.mem_compl_iff, goodSqEvent_def, Set.mem_ofPred_eq, not_le] at hω
  have hmul := mul_lt_mul_of_pos_left hω ht_pos
  have hsum_m₂ : ∑ r ∈ Finset.range t, (if δ r ω = aStar then m₂ r ω else 0) ≤
      (t : ℝ) * supSecMomStd P₁ P₂ 𝒢 aStar ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ supSecMomStd P₁ P₂ 𝒢 aStar ^ 2) fun r _ ↦ by
      split_ifs
      · rw [supSecMomStd_sq_eq hP₁ hP₂ h𝒢 aStar]
        exact le_csSup (bddAbove_pairSecondMoment hP₁ hP₂ h𝒢 aStar)
          ⟨pred r aStar ω, (hpred r aStar).1 ω, rfl⟩
      · exact sq_nonneg _).trans_eq (by simp)
  rw [Set.mem_ofPred_eq, show ∑ r ∈ Finset.range t,
      (if δ r ω = aStar then F r ω (X₁ r aStar ω, X₂ r aStar ω) else 0) =
      (∑ r ∈ Finset.range t, if δ r ω = aStar then roundDiff pred X₁ X₂ r aStar ω ^ 2 else 0) -
        ∑ r ∈ Finset.range t, if δ r ω = aStar then m₂ r ω else 0 by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [F, H]; rw [roundDiff_def]; split_ifs <;> ring]
  rw [show (t : ℝ) * ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
      (if δ r ω = aStar then roundDiff pred X₁ X₂ r aStar ω ^ 2 else 0)) =
      ∑ r ∈ Finset.range t,
        (if δ r ω = aStar then roundDiff pred X₁ X₂ r aStar ω ^ 2 else 0) by
      field_simp [ht_pos.ne']] at hmul; linarith

/-- Joint high-probability bound for `goodEvent` (`G'_t = G'_{t,1} ∩ G'_{t,2}`):
`1 - 2 / t^2 ≤ P.real (goodEvent ... t)` for every `t ≥ 1`. -/
theorem measureReal_goodEvent_ge [IsProbabilityMeasure P]
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) {t : ℕ} (ht : 1 ≤ t) :
    1 - 2 / (t : ℝ) ^ 2 ≤ P.real (goodEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar gStar t) := by
  have h1 := probReal_compl_eq_one_sub (μ := P) (measurableSet_goodEvent hSrc h𝒢 hpred hgStar t)
  have hu := measureReal_union_le (μ := P) (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ
    (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ
  rw [show (goodEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar gStar t)ᶜ =
    (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ ∪
      (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ by rw [goodEvent_def, Set.compl_inter]] at h1
  linarith [measureReal_goodMeanEvent_compl_le hSrc hP₁ hP₂ h𝒢 hgStar ht,
    measureReal_goodSqEvent_compl_le hSrc hP₁ hP₂ h𝒢 hpred aStar ht,
    show 1 / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2 = 2 / (t : ℝ) ^ 2 by ring]

end FreedmanGoodEvents

/-! ### Stopping-Time Threshold Schedules and Asymptotic Existence -/

section Thresholds

noncomputable section

/-- Right-hand side threshold function for the linear low-sum failure event `D_{t,2}`. -/
def rhsT2 (K : ℕ) (σ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) : ℝ :=
  48 / (t : ℝ) * Real.log ((t : ℝ) / α) + 2 * ((K : ℝ) - 1) / Real.sqrt t + rSeq t +
    σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t)
lemma rhsT2_def (K : ℕ) (σ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT2 K σ α rSeq t = 48 / (t : ℝ) * Real.log ((t : ℝ) / α) + 2 * ((K : ℝ) - 1) / Real.sqrt t +
      rSeq t + σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t) := (rfl)

/-- Right-hand side threshold function for the negative-sum failure event `D_{t,3}`. -/
def rhsT3 (K : ℕ) (σ : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) : ℝ :=
  2 * ((K : ℝ) - 1) / Real.sqrt t + rSeq t +
    σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t)
lemma rhsT3_def (K : ℕ) (σ : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT3 K σ rSeq t = 2 * ((K : ℝ) - 1) / Real.sqrt t + rSeq t +
      σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t) := (rfl)

/-- Right-hand side threshold function for the quadratic low-mean failure event `D_{t,1}`. -/
def rhsT1 (K : ℕ) (σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) : ℝ :=
  rSeq t + 9 * σ * Real.sqrt (2 * Real.log ((t : ℝ) / α) / t) +
    7 * Real.sqrt (2 * tildeσ) * (Real.log ((t : ℝ) / α) / t) ^ (3 / 4 : ℝ) +
    11 * Real.log ((t : ℝ) / α) / t + 2 * ((K : ℝ) - 1) / Real.sqrt t +
    7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ)
lemma rhsT1_def (K : ℕ) (σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT1 K σ tildeσ α rSeq t = rSeq t + 9 * σ * Real.sqrt (2 * Real.log ((t : ℝ) / α) / t) +
      7 * Real.sqrt (2 * tildeσ) * (Real.log ((t : ℝ) / α) / t) ^ (3 / 4 : ℝ) +
      11 * Real.log ((t : ℝ) / α) / t + 2 * ((K : ℝ) - 1) / Real.sqrt t +
      7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ) := (rfl)

/-- Tail threshold `t₄` ensuring `3 ≤ t` and `392 * log (t / α) ≤ t` for all `t ≥ t₄`. -/
def stopThreshT4 (α : ℝ) : ℕ :=
  sInf {T : ℕ | 3 ≤ T ∧ ∀ t ≥ T, 392 * Real.log ((t : ℝ) / α) ≤ (t : ℝ)}
lemma stopThreshT4_def (α : ℝ) : stopThreshT4 α =
    sInf {T : ℕ | 3 ≤ T ∧ ∀ t ≥ T, 392 * Real.log ((t : ℝ) / α) ≤ (t : ℝ)} := (rfl)

/-- Tail threshold `t₂` ensuring `1 ≤ t` and `rhsT2 K σ α rSeq t ≤ D / 2` for all `t ≥ t₂`. -/
def stopThreshT2 (K : ℕ) (D σ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT2 K σ α rSeq t ≤ D / 2}
lemma stopThreshT2_def (K : ℕ) (D σ α : ℝ) (rSeq : ℕ → ℝ) : stopThreshT2 K D σ α rSeq =
    sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT2 K σ α rSeq t ≤ D / 2} := (rfl)

/-- Tail threshold `t₃` ensuring `1 ≤ t` and `rhsT3 K σ rSeq t ≤ D / 2` for all `t ≥ t₃`. -/
def stopThreshT3 (K : ℕ) (D σ : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT3 K σ rSeq t ≤ D / 2}
lemma stopThreshT3_def (K : ℕ) (D σ : ℝ) (rSeq : ℕ → ℝ) :
    stopThreshT3 K D σ rSeq = sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT3 K σ rSeq t ≤ D / 2} := (rfl)

/-- Tail threshold `t₁` ensuring `1 ≤ t` and `rhsT1 K σ tildeσ α rSeq t ≤ D / 2` for `t ≥ t₁`. -/
def stopThreshT1 (K : ℕ) (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT1 K σ tildeσ α rSeq t ≤ D / 2}
lemma stopThreshT1_def (K : ℕ) (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) :
    stopThreshT1 K D σ tildeσ α rSeq =
      sInf {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT1 K σ tildeσ α rSeq t ≤ D / 2} := (rfl)

end

private lemma exists_mem_tail_of_tendsto_zero {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (𝓝 0)) : {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, f t ≤ c}.Nonempty := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf) c hc
  refine ⟨max 1 N, le_max_left 1 N, fun t ht ↦ ?_⟩
  have hlt := hN t ((le_max_right 1 N).trans ht); rw [Real.dist_eq, sub_zero] at hlt
  exact ((abs_lt.mp hlt).2).le

private lemma tendsto_inv_sqrt_nat : Tendsto (fun t : ℕ ↦ (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨Nat.ceil ((1 / ε) ^ 2) + 1, fun t ht ↦ ?_⟩
  have h1 : (1 / ε) ^ 2 < (t : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast (by omega : Nat.ceil ((1 / ε) ^ 2) < t))
  have hsqrt : 1 / ε < Real.sqrt t := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)] using Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_lt_comm₀ (lt_trans (by positivity) hsqrt) hε, ← one_div]; exact hsqrt

private lemma tendsto_log_div_alpha_div_nat {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℕ ↦ Real.log ((t : ℝ) / α) / (t : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.mpr ⟨max 1 (Nat.ceil α), fun t ht ↦
    div_nonneg (Real.log_nonneg ((one_le_div hα).mpr ((Nat.le_ceil α).trans
      (by exact_mod_cast (le_max_right 1 _).trans ht)))) (Nat.cast_nonneg t)⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    (by simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (2 / Real.sqrt α))
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos ht_pos hα))
  rw [Real.log_sqrt (div_nonneg ht_pos.le hα.le), Real.sqrt_div ht_pos.le] at h1
  exact (div_le_div_of_nonneg_right (by linarith :
    Real.log ((t : ℝ) / α) ≤ 2 * (Real.sqrt t / Real.sqrt α)) ht_pos.le).trans_eq (by
      have hsq := Real.mul_self_sqrt ht_pos.le
      field_simp [(Real.sqrt_pos.mpr ht_pos).ne', (Real.sqrt_pos.mpr hα).ne', ht_pos.ne']; linarith)

private lemma tendsto_rhsT3 (K : ℕ) (σ : ℝ) {rSeq : ℕ → ℝ} (hr : Tendsto rSeq atTop (𝓝 0)) :
    Tendsto (rhsT3 K σ rSeq) atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [div_one] using tendsto_log_div_alpha_div_nat zero_lt_one
  have h2 : Tendsto (fun t : ℕ ↦ 2 * ((K : ℝ) - 1) / Real.sqrt t) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using tendsto_inv_sqrt_nat.const_mul (2 * ((K : ℝ) - 1))
  have h4 : Tendsto (fun t : ℕ ↦ σ * Real.sqrt (4 * Real.log t / t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp (by
        simpa only [mul_zero, mul_div_assoc] using hlog.const_mul 4)).const_mul σ
  have h5 : Tendsto (fun t : ℕ ↦ 8 * Real.log (t : ℝ) / (3 * (t : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, div_mul_div_comm] using hlog.const_mul (8 / 3 : ℝ)
  rw [show rhsT3 K σ rSeq = fun t ↦ _ from funext (rhsT3_def K σ rSeq)]
  simpa only [add_zero] using ((h2.add hr).add h4).add h5

/-- Existence of a finite tail threshold for `stopThreshT4`. -/
theorem exists_mem_stopThreshT4 {α : ℝ} (hα : 0 < α) :
    {T : ℕ | 3 ≤ T ∧ ∀ t ≥ T, 392 * Real.log ((t : ℝ) / α) ≤ (t : ℝ)}.Nonempty := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by
    simpa only [mul_zero] using (tendsto_log_div_alpha_div_nat hα).const_mul 392)) 1 zero_lt_one
  refine ⟨max 3 N, le_max_left 3 N, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlt := hN t ((le_max_right 3 N).trans ht); rw [Real.dist_eq, sub_zero] at hlt
  have hmul := mul_le_mul_of_nonneg_right ((abs_lt.mp hlt).2).le ht_pos.le
  rw [show 392 * (Real.log ((t : ℝ) / α) / (t : ℝ)) * (t : ℝ) =
    392 * Real.log ((t : ℝ) / α) by field_simp [ht_pos.ne']] at hmul; linarith

/-- Existence of a finite tail threshold for `stopThreshT3`. -/
theorem exists_mem_stopThreshT3 (K : ℕ) {D : ℝ} (hD : 0 < D) (σ : ℝ) {rSeq : ℕ → ℝ}
    (hr : Tendsto rSeq atTop (𝓝 0)) :
    {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT3 K σ rSeq t ≤ D / 2}.Nonempty :=
  exists_mem_tail_of_tendsto_zero (half_pos hD) (tendsto_rhsT3 K σ hr)

/-- Existence of a finite tail threshold for `stopThreshT2`. -/
theorem exists_mem_stopThreshT2 (K : ℕ) {D : ℝ} (hD : 0 < D) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    {rSeq : ℕ → ℝ} (hr : Tendsto rSeq atTop (𝓝 0)) :
    {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT2 K σ α rSeq t ≤ D / 2}.Nonempty := by
  refine exists_mem_tail_of_tendsto_zero (half_pos hD) ?_
  rw [show rhsT2 K σ α rSeq = fun t : ℕ ↦ 48 / (t : ℝ) * Real.log ((t : ℝ) / α) +
      rhsT3 K σ rSeq t by ext t; rw [rhsT2_def, rhsT3_def]; ring]
  simpa only [add_zero, mul_zero, div_mul_eq_mul_div, mul_div_assoc] using
    ((tendsto_log_div_alpha_div_nat hα).const_mul 48).add (tendsto_rhsT3 K σ hr)

/-- Existence of a finite tail threshold for `stopThreshT1`. -/
theorem exists_mem_stopThreshT1 (K : ℕ) {D : ℝ} (hD : 0 < D) (σ tildeσ : ℝ) {α : ℝ}
    (hα : 0 < α) {rSeq : ℕ → ℝ} (hr : Tendsto rSeq atTop (𝓝 0)) :
    {T : ℕ | 1 ≤ T ∧ ∀ t ≥ T, rhsT1 K σ tildeσ α rSeq t ≤ D / 2}.Nonempty := by
  have hlu := tendsto_log_div_alpha_div_nat hα
  have h2 : Tendsto (fun t : ℕ ↦ 9 * σ * Real.sqrt (2 * Real.log ((t : ℝ) / α) / t))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp (by
        simpa only [mul_zero, mul_div_assoc] using hlu.const_mul 2)).const_mul (9 * σ)
  have h3 : Tendsto (fun t : ℕ ↦
      7 * Real.sqrt (2 * tildeσ) * (Real.log ((t : ℝ) / α) / t) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).tendsto 0).comp hlu
    rw [Real.zero_rpow (by norm_num)] at hp
    simpa only [Function.comp_def, mul_zero] using hp.const_mul (7 * Real.sqrt (2 * tildeσ))
  have h4 : Tendsto (fun t : ℕ ↦ 11 * Real.log ((t : ℝ) / α) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlu.const_mul 11
  have h5 : Tendsto (fun t : ℕ ↦ 2 * ((K : ℝ) - 1) / Real.sqrt t) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using tendsto_inv_sqrt_nat.const_mul (2 * ((K : ℝ) - 1))
  have h6 : Tendsto (fun t : ℕ ↦
      7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun t ht ↦ by positivity⟩)
      (eventually_atTop.mpr ⟨max 1 (Nat.ceil α), fun t ht ↦ ?_⟩) (by
        simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
          ((Real.continuous_sqrt.tendsto 0).comp hlu).const_mul
            (7 * Real.sqrt (max ((K : ℝ) - 1) 0)))
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ((le_max_left 1 _).trans ht)
    have hL_nn : 0 ≤ Real.log ((t : ℝ) / α) := Real.log_nonneg ((one_le_div hα).mpr
      ((Nat.le_ceil α).trans (by exact_mod_cast ((le_max_right 1 _).trans ht))))
    have ht_pow : Real.sqrt t ≤ (t : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hK_le : ((K : ℝ) - 1) * Real.log ((t : ℝ) / α) ≤
        max ((K : ℝ) - 1) 0 * Real.log ((t : ℝ) / α) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hL_nn
    exact (by gcongr : _ ≤ 7 * Real.sqrt (max ((K : ℝ) - 1) 0 * Real.log ((t : ℝ) / α)) /
      Real.sqrt t).trans_eq (by rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_div hL_nn]; ring)
  refine exists_mem_tail_of_tendsto_zero (half_pos hD) ?_
  rw [show rhsT1 K σ tildeσ α rSeq = fun t ↦ _ from funext (rhsT1_def K σ tildeσ α rSeq)]
  simpa only [add_zero] using ((((hr.add h2).add h3).add h4).add h5).add h6

end Thresholds

/-! ### Failure-Event Probability Bounds (`D_{t,2}`, `D_{t,3}`, and `D_{t,1}`) -/

section FailureEventBounds

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {K : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}
  {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
  {aStar : Fin K} {gStar : 𝒳 → ℝ} {rSeq : ℕ → ℝ}

private lemma sqrt_four_log_div_le_half {t : ℕ} (ht : 68 ≤ t) :
    Real.sqrt (4 * Real.log t / t) ≤ 1 / 2 := by
  have h68 : 16 * Real.log 68 ≤ (68 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 32) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, pow_zero,
      div_one, zero_add, pow_one, Nat.cast_one, Nat.cast_mul] at h
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 68)
      (show (68 : ℝ) ≤ Real.exp (17 / 4) by
        rw [show Real.exp (17 / 4) = Real.exp (17 / 32) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
        exact (by norm_num : (68 : ℝ) ≤
          (1 + (17 / 32 : ℝ) + (17 / 32) ^ 2 / 2 + (17 / 32) ^ 3 / 6) ^ 8).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 8))
    rw [Real.log_exp] at hlog; linarith
  have ht68 : (68 : ℝ) ≤ t := by exact_mod_cast ht
  have h16 : 16 * Real.log (t : ℝ) ≤ (t : ℝ) := by
    have hratio := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t : ℝ) / 68)
    rw [show Real.log (t : ℝ) = Real.log 68 + Real.log ((t : ℝ) / 68) by
      rw [Real.log_div (by linarith) (by norm_num)]; ring]; linarith
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith : (0 : ℝ) < t)).mpr (by linarith))).trans_eq
    (Real.sqrt_sq (by norm_num))

private lemma sum_erase_sourceCount_le {t : ℕ} {ω : Ω} (hE : ω ∈ suboptBoundedEvent δ aStar t) :
    ∑ k ∈ Finset.univ.erase aStar, (sourceCount δ k t ω : ℝ) ≤ ((K : ℝ) - 1) * Real.sqrt t := by
  rw [suboptBoundedEvent_def, Set.mem_ofPred_eq] at hE
  exact (Finset.sum_le_sum fun k hk ↦ hE k (Finset.mem_erase.mp hk).1).trans_eq (by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos aStar), Nat.cast_one])

private lemma sum_erase_abs_le_of_suboptBounded {f : ℕ → Fin K → Ω → ℝ}
    (hf : ∀ s k ω, |f s k ω| ≤ 1) {t : ℕ} {ω : Ω} (hE : ω ∈ suboptBoundedEvent δ aStar t) :
    |∑ k ∈ Finset.univ.erase aStar, ∑ s ∈ Finset.range t, (if δ s ω = k then f s k ω else 0)| ≤
      ((K : ℝ) - 1) * Real.sqrt t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (sum_erase_sourceCount_le hE))
  rw [sourceCount_def, Nat.cast_sum]; push_cast
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
    split_ifs <;> simp [hf s k ω])

private lemma selectedDiff_avg_lower_on_good
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) {t : ℕ} (ht : 1 ≤ t) {ω : Ω}
    (hE : ω ∈ suboptBoundedEvent δ aStar t)
    (hEr : ω ∈ regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)
    (hG1 : ω ∈ goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t) :
    discrepancy P₁ P₂ 𝒢 aStar - discrepancy P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log t / t) -
        (2 * ((K : ℝ) - 1) / Real.sqrt t + rSeq t +
          supStd P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t)) ≤
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [(by exact_mod_cast Fin.pos aStar : (1 : ℝ) ≤ K)]
  have herase := sum_erase_sourceCount_le hE
  have hsqrt_div : Real.sqrt t / (t : ℝ) = (Real.sqrt t)⁻¹ := by
    have hsq := Real.mul_self_sqrt ht_pos.le; field_simp [hsq_pos.ne', ht_pos.ne']; linarith
  have hcnt_aStar : 1 - ((K : ℝ) - 1) / Real.sqrt t ≤
      (sourceCount δ aStar t ω : ℝ) / (t : ℝ) := by
    have hsum : (sourceCount δ aStar t ω : ℝ) +
        ∑ k ∈ Finset.univ.erase aStar, (sourceCount δ k t ω : ℝ) = (t : ℝ) := by
      have h := Finset.add_sum_erase Finset.univ (fun k ↦ sourceCount δ k t ω)
        (Finset.mem_univ aStar); rw [sum_sourceCount_eq] at h; exact_mod_cast h
    have h2 := div_le_div_of_nonneg_right (by linarith :
      (t : ℝ) - ((K : ℝ) - 1) * Real.sqrt t ≤ (sourceCount δ aStar t ω : ℝ)) ht_pos.le
    rwa [sub_div, div_self ht_pos.ne', mul_div_assoc, hsqrt_div, ← div_eq_mul_inv] at h2
  have hsplit_sel : (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0) -
      ((K : ℝ) - 1) / Real.sqrt t ≤
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω := by
    have hsub_ge := (abs_le.mp (sum_erase_abs_le_of_suboptBounded
      (fun s k ω' ↦ abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω') hE)).1
    rw [show ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω =
        (∑ s ∈ Finset.range t, if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0) +
        ∑ k ∈ Finset.univ.erase aStar,
          ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 by
      simp_rw [selectedDiff_eq_sum_ite]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)], mul_add]
    have hdiv := mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr ht_pos.le)
    rw [mul_neg, ← div_eq_inv_mul, mul_div_assoc, hsqrt_div, ← div_eq_mul_inv] at hdiv; linarith
  have hreg : (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0) - rSeq t ≤
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
        (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0) := by
    rw [regretBoundedEvent_def, Set.mem_ofPred_eq] at hEr
    have h2 := mul_le_mul_of_nonneg_left
      (sum_sub_indivRegret_le_roundDiff h𝒢 δ hpred X₁ X₂ aStar t ω hgStar.1)
      (inv_nonneg.mpr ht_pos.le)
    rw [mul_sub, show (t : ℝ)⁻¹ * indivRegret 𝒢 δ pred X₁ X₂ aStar t ω =
      indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) by ring] at h2; linarith
  rw [goodMeanEvent_def, Set.mem_ofPred_eq] at hG1
  have hD_cnt : discrepancy P₁ P₂ 𝒢 aStar - ((K : ℝ) - 1) / Real.sqrt t ≤
      discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hcnt_aStar
      (discrepancy_nonneg_of_symmetric hP₁ hP₂ h𝒢 hSym aStar)
    nlinarith [discrepancy_le_one hP₁ hP₂ h𝒢 aStar, div_nonneg hK1 hsq_pos.le]
  have hsec := mul_le_mul_of_nonneg_right (supSecMomStd_le_add hP₁ hP₂ h𝒢 hSym aStar)
    (Real.sqrt_nonneg (4 * Real.log t / t))
  rw [add_mul] at hsec
  linarith [show 2 * ((K : ℝ) - 1) / Real.sqrt t =
    ((K : ℝ) - 1) / Real.sqrt t + ((K : ℝ) - 1) / Real.sqrt t by ring]

private lemma measureReal_le_union3 [IsFiniteMeasure P] {A B C D : Set Ω}
    (h : A ⊆ B ∪ C ∪ D) : P.real A ≤ P.real B + P.real C + P.real D :=
  (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (by linarith [measureReal_union_le (μ := P) B C]))

private lemma measureReal_avg_lt_le_union3 [IsFiniteMeasure P]
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    {t : ℕ} (ht68 : 68 ≤ t) {c : ℝ}
    (hc : c + rhsT3 K (supStd P₁ P₂ 𝒢 aStar) rSeq t ≤ discrepancy P₁ P₂ 𝒢 aStar / 2) :
    P.real {ω | (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω < c} ≤
      P.real (suboptBoundedEvent δ aStar t)ᶜ +
        P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ +
        P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ := by
  have hsq_half := sqrt_four_log_div_le_half ht68
  refine measureReal_le_union3 fun ω hlt ↦ ?_
  by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
  obtain ⟨⟨hE, hEr⟩, hG1⟩ := hnot
  have hlow := selectedDiff_avg_lower_on_good hP₁ hP₂ h𝒢 hSym hpred hgStar (by omega) hE hEr hG1
  rw [Set.mem_ofPred_eq] at hlt; rw [rhsT3_def] at hc; nlinarith

/-- Upper bound on the probability of the linear low-sum failure event `D_{t,2}` for all
`t ≥ max 68 (stopThreshT2 ...)`. -/
theorem measureReal_wealthSmallLinearEvent_le [IsFiniteMeasure P]
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    {α : ℝ} (hα : 0 < α) (hr_tend : Tendsto rSeq atTop (𝓝 0)) {t : ℕ}
    (ht : max 68
      (stopThreshT2 K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) α rSeq) ≤ t) :
    P.real (wealthSmallLinearEvent (selectedDiff δ pred X₁ X₂) α t) ≤
      P.real (suboptBoundedEvent δ aStar t)ᶜ +
        P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ +
        P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ := by
  have hrhs := (Nat.sInf_mem (exists_mem_stopThreshT2 K hD (supStd P₁ P₂ 𝒢 aStar) hα hr_tend)).2
    t ((le_max_right _ _).trans ht)
  rw [wealthSmallLinearEvent_def]
  refine measureReal_avg_lt_le_union3 hP₁ hP₂ h𝒢 hSym hpred hgStar hD
    ((le_max_left _ _).trans ht) ?_
  rw [rhsT2_def] at hrhs; rw [rhsT3_def]
  linarith [show 48 * (t : ℝ)⁻¹ * Real.log ((t : ℝ) / α) =
    48 / (t : ℝ) * Real.log ((t : ℝ) / α) by ring]

/-- Upper bound on the probability of the negative-sum failure event `D_{t,3}` for all
`t ≥ max 68 (stopThreshT3 ...)`. -/
theorem measureReal_wealthNegSumEvent_le [IsFiniteMeasure P]
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    (hr_tend : Tendsto rSeq atTop (𝓝 0)) {t : ℕ}
    (ht : max 68
      (stopThreshT3 K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar) rSeq) ≤ t) :
    P.real (wealthNegSumEvent (selectedDiff δ pred X₁ X₂) t) ≤
      P.real (suboptBoundedEvent δ aStar t)ᶜ +
        P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ +
        P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ := by
  have hrhs := (Nat.sInf_mem (exists_mem_stopThreshT3 K hD (supStd P₁ P₂ 𝒢 aStar) hr_tend)).2
    t ((le_max_right _ _).trans ht)
  rw [wealthNegSumEvent_def]
  exact measureReal_avg_lt_le_union3 hP₁ hP₂ h𝒢 hSym hpred hgStar hD ((le_max_left _ _).trans ht)
    (by linarith)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  (Real.sqrt_le_sqrt (by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)])).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)))

/-- Upper bound on the probability of the quadratic low-mean failure event `D_{t,1}` for all
`t ≥ max (stopThreshT1 ...) (stopThreshT4 α)`. -/
theorem measureReal_wealthSmallQuadEvent_le [IsFiniteMeasure P]
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢) (hpred : IsPredStrategy ℱ 𝒢 pred)
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr_tend : Tendsto rSeq atTop (𝓝 0)) {t : ℕ}
    (ht : max (stopThreshT1 K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
        (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq) (stopThreshT4 α) ≤ t) :
    P.real (wealthSmallQuadEvent (selectedDiff δ pred X₁ X₂) α t) ≤
      P.real (suboptBoundedEvent δ aStar t)ᶜ +
        P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ +
        P.real (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ +
        P.real (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ := by
  let D : ℝ := discrepancy P₁ P₂ 𝒢 aStar
  let σ : ℝ := supStd P₁ P₂ 𝒢 aStar
  let tildeσ : ℝ := supSecMomStd P₁ P₂ 𝒢 aStar
  have ht4_mem := Nat.sInf_mem (exists_mem_stopThreshT4 hα)
  have ht4 : stopThreshT4 α ≤ t := (le_max_right _ _).trans ht
  have ht3 : 3 ≤ t := ht4_mem.1.trans ht4
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hrhs := (Nat.sInf_mem (exists_mem_stopThreshT1 K hD σ tildeσ hα hr_tend)).2 t
    ((le_max_left _ _).trans ht)
  set L : ℝ := Real.log ((t : ℝ) / α)
  set u : ℝ := L / (t : ℝ)
  have hlog_le_L : Real.log t ≤ L := Real.log_le_log ht_pos ((le_div_iff₀ hα).mpr (by nlinarith))
  have hL_pos : 0 < L :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < t))) hlog_le_L
  have hu_pos : 0 < u := div_pos hL_pos ht_pos
  have h392u : 392 * u ≤ 1 := by
    dsimp only [u]; rw [mul_div_assoc', div_le_one ht_pos]; exact ht4_mem.2 t ht4
  have h9sq : 9 * Real.sqrt u ≤ 1 / 2 := (Real.sqrt_sq (by positivity)).symm.trans_le
    ((Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hu_pos.le]; linarith)).trans_eq
      (Real.sqrt_sq (by norm_num)))
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [(by exact_mod_cast Fin.pos aStar : (1 : ℝ) ≤ K)]
  have h4log : Real.sqrt (4 * Real.log t / t) ≤ 2 * Real.sqrt u :=
    (Real.sqrt_le_sqrt (show 4 * Real.log t / t ≤ 4 * u by
      dsimp only [u]; rw [mul_div_assoc]; gcongr)).trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
  have hsub : wealthSmallQuadEvent (selectedDiff δ pred X₁ X₂) α t ⊆
      (((suboptBoundedEvent δ aStar t)ᶜ ∪ (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ) ∪
          (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ) ∪
        (goodMeanEvent P₁ P₂ 𝒢 δ X₁ X₂ aStar gStar t)ᶜ := by
    intro ω hD1; by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨⟨⟨hE, hEr⟩, hG2⟩, hG1⟩ := hnot
    have hlow := selectedDiff_avg_lower_on_good hP₁ hP₂ h𝒢 hSym hpred hgStar (by omega) hE hEr hG1
    rw [wealthSmallQuadEvent_def, Set.mem_ofPred_eq] at hD1
    set Qsel : ℝ := (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω ^ 2
    set QaStar : ℝ := (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
      (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω ^ 2 else 0)
    have hQsel_nn : 0 ≤ Qsel :=
      mul_nonneg (inv_nonneg.mpr ht_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hQaStar_nn : 0 ≤ QaStar := mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    have hmean_le : (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω ≤
        7 * Real.sqrt Qsel * Real.sqrt u := (le_abs_self _).trans (abs_le_of_sq_le_sq (by
      rw [show (7 * Real.sqrt Qsel * Real.sqrt u) ^ 2 = 49 * Qsel * u by
        rw [mul_pow, mul_pow, Real.sq_sqrt hQsel_nn, Real.sq_sqrt hu_pos.le]; ring]
      rw [show (t : ℝ)⁻¹ * L = u by dsimp only [u]; ring] at hD1
      nlinarith [mul_nonneg hQsel_nn hu_pos.le]) (by positivity))
    have hQsel_le : Qsel ≤ QaStar + ((K : ℝ) - 1) / Real.sqrt t := by
      have hrest_le := (le_abs_self _).trans (sum_erase_abs_le_of_suboptBounded
        (f := fun s k ω' ↦ roundDiff pred X₁ X₂ s k ω' ^ 2) (fun s k ω' ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; simpa only [one_pow] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω') 2) hE)
      have hsqrt_div : (t : ℝ)⁻¹ * (((K : ℝ) - 1) * Real.sqrt t) =
          ((K : ℝ) - 1) / Real.sqrt t := by
        field_simp [hsq_pos.ne', ht_pos.ne']; rw [Real.sq_sqrt ht_pos.le]; ring
      dsimp only [Qsel, QaStar]
      rw [show ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω ^ 2 =
          (∑ s ∈ Finset.range t, if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω ^ 2 else 0) +
          ∑ k ∈ Finset.univ.erase aStar, ∑ s ∈ Finset.range t,
            (if δ s ω = k then roundDiff pred X₁ X₂ s k ω ^ 2 else 0) by
        simp_rw [show ∀ s, selectedDiff δ pred X₁ X₂ s ω ^ 2 =
          ∑ k : Fin K, if δ s ω = k then roundDiff pred X₁ X₂ s k ω ^ 2 else 0 from
          fun s ↦ by simp [selectedDiff_def]]
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)], mul_add]
      linarith [mul_le_mul_of_nonneg_left hrest_le (inv_nonneg.mpr ht_pos.le)]
    have hexp_term : Real.sqrt (((K : ℝ) - 1) / Real.sqrt t) * Real.sqrt u =
        Real.sqrt (((K : ℝ) - 1) * L) / (t : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.sqrt_mul (div_nonneg hK1 hsq_pos.le),
        show ((K : ℝ) - 1) / Real.sqrt t * u = (((K : ℝ) - 1) * L) / (Real.sqrt t * t) by
          dsimp only [u]; ring, Real.sqrt_div (mul_nonneg hK1 hL_pos.le)]
      congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add_one ht_pos.ne',
        ← Real.rpow_mul ht_pos.le]; norm_num
    rw [goodSqEvent_def, Set.mem_ofPred_eq] at hG2
    have hsqrt_QaStar : Real.sqrt QaStar ≤ tildeσ +
        Real.sqrt (2 * tildeσ) * Real.sqrt (Real.sqrt u) + Real.sqrt (4 / 3 : ℝ) * Real.sqrt u := by
      have h1 := (Real.sqrt_le_sqrt hG2).trans (sqrt_add_le_sqrt_add_sqrt (by positivity)
        (by positivity))
      have h2 := sqrt_add_le_sqrt_add_sqrt (sq_nonneg tildeσ)
        (mul_nonneg (Real.sqrt_nonneg (supSqVar P₁ P₂ 𝒢 aStar))
          (Real.sqrt_nonneg (4 * Real.log t / t)))
      rw [Real.sqrt_sq (supSecMomStd_nonneg P₁ P₂ 𝒢 aStar)] at h2
      have hmid : Real.sqrt (Real.sqrt (supSqVar P₁ P₂ 𝒢 aStar) * Real.sqrt (4 * Real.log t / t)) ≤
          Real.sqrt (2 * tildeσ) * Real.sqrt (Real.sqrt u) :=
        (Real.sqrt_le_sqrt (by
          have := mul_le_mul (sqrt_supSqVar_le_supSecMomStd hP₁ hP₂ h𝒢 aStar) h4log
            (Real.sqrt_nonneg _) (supSecMomStd_nonneg P₁ P₂ 𝒢 aStar); linarith)).trans_eq
          (Real.sqrt_mul (mul_nonneg (by norm_num) (supSecMomStd_nonneg P₁ P₂ 𝒢 aStar)) _)
      have htail : Real.sqrt (4 * Real.log t / (3 * t)) ≤ Real.sqrt (4 / 3 : ℝ) * Real.sqrt u :=
        (Real.sqrt_le_sqrt (by dsimp only [u]; rw [div_mul_div_comm]; gcongr)).trans_eq
          (Real.sqrt_mul (by norm_num) _)
      linarith
    have hu34 : Real.sqrt (Real.sqrt u) * Real.sqrt u = u ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le,
        ← Real.rpow_add hu_pos]; norm_num
    have hstrict : (8 / 3 + 7 * Real.sqrt (4 / 3 : ℝ)) * u < 11 * u :=
      mul_lt_mul_of_pos_right (by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3),
          Real.sqrt_nonneg (4 / 3 : ℝ)]) hu_pos
    have hcomb1 : (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω ≤
        7 * (σ + D) * Real.sqrt u + 7 * Real.sqrt (2 * tildeσ) * u ^ (3 / 4 : ℝ) +
          7 * Real.sqrt (4 / 3 : ℝ) * u +
          7 * Real.sqrt (((K : ℝ) - 1) * L) / (t : ℝ) ^ (3 / 4 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (((Real.sqrt_le_sqrt hQsel_le).trans
          (sqrt_add_le_sqrt_add_sqrt hQaStar_nn (div_nonneg hK1 hsq_pos.le))).trans
          (add_le_add hsqrt_QaStar le_rfl)) (by norm_num : (0 : ℝ) ≤ 7)) (Real.sqrt_nonneg u)
      have h1 := mul_le_mul_of_nonneg_right
        (show 7 * tildeσ ≤ 7 * (σ + D) by linarith [supSecMomStd_le_add hP₁ hP₂ h𝒢 hSym aStar])
        (Real.sqrt_nonneg u)
      linarith [show 7 * (Real.sqrt (2 * tildeσ) * Real.sqrt (Real.sqrt u)) * Real.sqrt u =
          7 * Real.sqrt (2 * tildeσ) * u ^ (3 / 4 : ℝ) by rw [mul_assoc, mul_assoc, hu34]; ring,
        show 7 * (Real.sqrt (4 / 3 : ℝ) * Real.sqrt u) * Real.sqrt u =
          7 * Real.sqrt (4 / 3 : ℝ) * u by
            rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hu_pos.le]; ring,
        show 7 * Real.sqrt (((K : ℝ) - 1) / Real.sqrt t) * Real.sqrt u =
          7 * Real.sqrt (((K : ℝ) - 1) * L) / (t : ℝ) ^ (3 / 4 : ℝ) by
            rw [mul_assoc, hexp_term, mul_div_assoc]]
    rw [rhsT1_def, show 2 * Real.log ((t : ℝ) / α) / t = 2 * u by dsimp only [u, L]; ring,
      show 11 * Real.log ((t : ℝ) / α) / t = 11 * u by dsimp only [u, L]; ring] at hrhs
    nlinarith [show 8 * Real.log t / (3 * t) ≤ (8 / 3 : ℝ) * u by
        dsimp only [u]; rw [div_mul_div_comm]; gcongr,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : u ≤ 2 * u))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (supStd_nonneg P₁ P₂ 𝒢 aStar)),
      mul_le_mul_of_nonneg_left h4log hD.le,
      mul_le_mul_of_nonneg_left h4log (supStd_nonneg P₁ P₂ 𝒢 aStar)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by linarith [measureReal_le_union3 (P := P) (A := ((suboptBoundedEvent δ aStar t)ᶜ ∪
      (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ) ∪
      (goodSqEvent P₁ P₂ 𝒢 δ pred X₁ X₂ aStar t)ᶜ) Subset.rfl]))

end FailureEventBounds

end Papers.arxiv_2512_22403

end
