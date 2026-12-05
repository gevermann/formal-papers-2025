module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Gloppen Johnsen, Lesia Mitridati,
   Jalal Kazempour, Line Roald, "Electrolyzers Bidding in Electricity Markets under Green
   Hydrogen Regulations and Uncertainty", arXiv:2507.20702, https://arxiv.org/abs/2507.20702.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.CDF
public import Papers.arxiv_2507_20702.OptimalPricesAndQuantities

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stepwise Bid Curve Derivation, Discrete CDF Bridge, and Step Count

Derives the horizontal and vertical segments of the electrolyzer's optimal stepwise day-ahead
bid curve `Q(λ^DA)` (both the interior non-breakpoint open intervals and the true closed-interval
sets including breakpoints), bridges the discrete green-signal distribution to
`ProbabilityTheory.cdf` and `ProbabilityTheory.empiricalCdfOfFintype`, proves that the empirical
bid price formula lies in `P(q)` on `(0, P^h)`, and establishes the exact horizontal step count.

## Main declarations

- `Papers.arxiv_2507_20702.optimalQuantities_interior_eq_Ioo`,
  `Papers.arxiv_2507_20702.optimalQuantities_stepPrice_eq`,
  `Papers.arxiv_2507_20702.optimalQuantities_grayValue_eq`,
  `Papers.arxiv_2507_20702.optimalQuantities_between_stepPrice_eq`.
- `Papers.arxiv_2507_20702.scenarioMeasure`, `isProbabilityMeasure_scenarioMeasure`,
  `cdf_scenarioMeasure`, `cdf_scenarioMeasure_eq_empiricalCdfOfFintype`.
- `Papers.arxiv_2507_20702.discreteBidPrice`,
  `Papers.arxiv_2507_20702.discreteBidPrice_eq_gray_add_greenSlope`,
  `Papers.arxiv_2507_20702.antitone_discreteBidPrice`,
  `Papers.arxiv_2507_20702.discreteBidPrice_mem_optimalPrices`,
  `Papers.arxiv_2507_20702.horizontalStepCount`,
  `Papers.arxiv_2507_20702.horizontalStepCount_eq`.

## Source correspondence

Formalizes `02_Methodology.tex` (Appendix B.4.2 and Appendix B.5, lines 451–466, 547–626,
`fig:step-curve-price-quantity-segments`) and `03_Results.tex` (Section 2.2, eq. (5)
`\label{eq:emirical_step_curve}`, lines 60–77, `CDFs`) of `arXiv:2507.20702`.

## Formalization Notes

- `02_Methodology.tex` lines 456–465 and 549–553 write open intervals `]0, P_1[`,
  `]P_{s-1}, P_s[`, and `]P_S, P^h[` for `Q(λ^DA)` at step prices; in fact, both endpoints belong
  to `optimalQuantities`, giving the closed intervals `Icc` proved in
  `optimalQuantities_stepPrice_eq` and `optimalQuantities_grayValue_eq`, while open intervals
  `Ioo` arise precisely when intersecting with `{p | 0 < p < P^h ∧ p ∉ range P^RES}`
  (`optimalQuantities_interior_eq_Ioo`).
- `03_Results.tex` line 74 states the scenario bid curve always has `S + 1` steps for `S`
  scenarios `< P^h`, omitting the boundary case `P_1 = 0` where `(0, P_1)` is empty (`S` steps);
  `horizontalStepCount_eq` proves the exact count `#{s | 0 < P^RES_s < P^h} + 1`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2507_20702

/-! ### 1. Interior Open-Interval Segments -/

/-- Characterization of non-breakpoint partial-capacity optimal quantities: intersecting `Q(λ^DA)`
with `{p ∈ (0, P^h) | p ∉ range P^RES}` yields the open intervals `(0, P_1)`, `(P_{s-1}, P_s)`,
and `(P_S, P^h)`. -/
theorem optimalQuantities_interior_eq_Ioo {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) :
    (optimalQuantities E G E.greenValue ∩
        (Set.Ioo 0 E.capacity \ Set.range G.level) =
        Set.Ioo 0 (G.level hG.firstIdx)) ∧
    (∀ s : Fin S, s ≠ hG.firstIdx →
      optimalQuantities E G (stepPrice E G s) ∩
          (Set.Ioo 0 E.capacity \ Set.range G.level) =
        Set.Ioo (G.level ⟨s.1 - 1, by omega⟩) (G.level s)) ∧
    (optimalQuantities E G E.grayValue ∩
        (Set.Ioo 0 E.capacity \ Set.range G.level) =
        Set.Ioo (G.level hG.lastIdx) E.capacity) := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_optimalQuantities_iff_mem_optimalPrices,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hlam, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp] at hlam
      refine ⟨hp.1, ?_⟩
      by_contra hge
      have h0_le : G.level hG.firstIdx ≤ p := not_lt.mp hge
      have h0_lt : G.level hG.firstIdx < p :=
        lt_of_le_of_ne h0_le fun heq ↦ hnot ⟨hG.firstIdx, heq⟩
      have hnot_in : hG.firstIdx ∉ Finset.univ.filter (fun s ↦ p < G.level s) ∪
          Finset.univ.filter (fun s ↦ p = G.level s) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨not_lt.mpr h0_lt.le, ne_of_gt h0_lt⟩
      have hsum_lt : greenWeight G p + resWeight G p < 1 := by
        have hr0 : resWeight G p = 0 := by
          rw [resWeight_def]
          exact Finset.sum_eq_zero fun s hs ↦
            absurd ⟨s, (Finset.mem_filter.mp hs).2.symm⟩ hnot
        rw [hr0, add_zero, greenWeight_def, ← hG.sum_prob]
        exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ _)
          (fun h ↦ hnot_in (Finset.mem_union_left _ h)) (hG.prob_pos hG.firstIdx)
          fun s _ _ ↦ hG.prob_nonneg s
      rw [Electrolyzer.greenValue_eq_grayValue_add] at hlam
      nlinarith [hlam.2]
    · rintro ⟨hp0, hp1⟩
      have hp : p ∈ Set.Ioo 0 E.capacity :=
        ⟨hp0, lt_of_lt_of_le hp1 (hG.level_le hG.firstIdx)⟩
      have hnot : p ∉ Set.range G.level := by
        rintro ⟨s, rfl⟩
        exact absurd hp1 (not_lt.mpr (hG.firstIdx_level_le s))
      have hgw : greenWeight G p = 1 := by
        rw [greenWeight_def]
        have hf : Finset.univ.filter (fun s : Fin S ↦ p < G.level s) = Finset.univ := by
          ext s; simp [lt_of_lt_of_le hp1 (hG.firstIdx_level_le s)]
        rw [hf, hG.sum_prob]
      refine ⟨?_, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp, hgw, Electrolyzer.greenValue_eq_grayValue_add]
      refine ⟨by linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)], ?_⟩
      linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)]
  · intro s hsne
    let sp : Fin S := ⟨s.1 - 1, by omega⟩
    have hspos : 0 < s.1 := fun_pos_iff.mpr hsne
    have hsp_lt : sp < s := by simp [sp, Fin.lt_def]; omega
    ext p
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_optimalQuantities_iff_mem_optimalPrices,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hlam, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp] at hlam
      have hr0 : resWeight G p = 0 := by
        rw [resWeight_def]
        exact Finset.sum_eq_zero fun t ht ↦
          absurd ⟨t, (Finset.mem_filter.mp ht).2.symm⟩ hnot
      rw [hr0, add_zero] at hlam
      have heq_w :
          ∑ i ∈ Finset.univ.filter (fun i ↦ p < G.level i), G.prob i =
            ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := by
        rw [← greenWeight_def]
        have h1 : E.grayValue + E.greenSlope * greenWeight G p = stepPrice E G s :=
          le_antisymm hlam.1 hlam.2
        rw [stepPrice_def] at h1
        exact mul_left_cancel₀ hSlope.ne' (by linarith)
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hp_lt : p < G.level sp :=
          lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ hnot ⟨sp, heq.symm⟩
        have hsp_in : sp ∈ Finset.univ.filter (fun i ↦ p < G.level i) := by
          simpa [Finset.mem_filter] using hp_lt
        have hsub : Finset.univ.filter (fun i ↦ s ≤ i) ⊆
            Finset.univ.filter (fun i ↦ p < G.level i) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hp_lt (hG.strictMono_level (lt_of_lt_of_le hsp_lt hi))
        have hlt_sum := Finset.sum_lt_sum_of_subset hsub hsp_in
          (by simp [not_le.mpr hsp_lt]) (hG.prob_pos sp) fun i _ _ ↦ hG.prob_nonneg i
        linarith
      · by_contra hge
        have hs_lt : G.level s < p :=
          lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hnot ⟨s, heq⟩
        have hsub : Finset.univ.filter (fun i ↦ p < G.level i) ⊆
            Finset.univ.filter (fun i ↦ s ≤ i) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hG.strictMono_level.lt_iff_lt.mp (lt_trans hs_lt hi)).le
        have hlt_sum := Finset.sum_lt_sum_of_subset hsub (by simp)
          (by simp [not_lt.mpr hs_lt.le]) (hG.prob_pos s) fun i _ _ ↦ hG.prob_nonneg i
        linarith
    · rintro ⟨hp1, hp2⟩
      have hp : p ∈ Set.Ioo 0 E.capacity :=
        ⟨lt_of_le_of_lt (hG.level_nonneg sp) hp1, lt_of_lt_of_le hp2 (hG.level_le s)⟩
      have hnot : p ∉ Set.range G.level := by
        rintro ⟨t, rfl⟩
        rcases lt_or_ge t s with hts | hst
        · have htsp : t ≤ sp := by simp [sp, Fin.le_def]; omega
          exact absurd hp1 (not_lt.mpr (hG.strictMono_level.monotone htsp))
        · exact absurd hp2 (not_lt.mpr (hG.strictMono_level.monotone hst))
      have hgw : greenWeight G p = ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := by
        rw [greenWeight_def]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hnot_le
          have hlt_s : i < s := lt_of_not_ge hnot_le
          have hle_sp : i ≤ sp := by simp [sp, Fin.le_def]; omega
          linarith [hG.strictMono_level.monotone hle_sp]
        · intro hsi
          exact lt_of_lt_of_le hp2 (hG.strictMono_level.monotone hsi)
      refine ⟨?_, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp, hgw, stepPrice_def]
      refine ⟨le_rfl, ?_⟩
      linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)]
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_optimalQuantities_iff_mem_optimalPrices,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hlam, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp] at hlam
      have hr0 : resWeight G p = 0 := by
        rw [resWeight_def]
        exact Finset.sum_eq_zero fun t ht ↦
          absurd ⟨t, (Finset.mem_filter.mp ht).2.symm⟩ hnot
      rw [hr0, add_zero] at hlam
      have hgw0 : greenWeight G p = 0 :=
        le_antisymm (by nlinarith [hlam.2]) (greenWeight_nonneg hG p)
      have hlt : G.level hG.lastIdx < p := by
        by_contra hle
        have hp_le : p ≤ G.level hG.lastIdx := not_lt.mp hle
        have hp_lt : p < G.level hG.lastIdx :=
          lt_of_le_of_ne hp_le fun heq ↦ hnot ⟨hG.lastIdx, heq.symm⟩
        have hpos : 0 < greenWeight G p := by
          rw [greenWeight_def]
          exact Finset.sum_pos' (fun i _ ↦ hG.prob_nonneg i)
            ⟨hG.lastIdx, by simpa [Finset.mem_filter] using hp_lt, hG.prob_pos hG.lastIdx⟩
        linarith
      exact ⟨hlt, hp.2⟩
    · rintro ⟨hp1, hp2⟩
      have hp : p ∈ Set.Ioo 0 E.capacity :=
        ⟨lt_of_le_of_lt (hG.level_nonneg hG.lastIdx) hp1, hp2⟩
      have hnot : p ∉ Set.range G.level := by
        rintro ⟨t, rfl⟩
        exact absurd hp1 (not_lt.mpr (hG.level_le_lastIdx t))
      have hgw : greenWeight G p = 0 := by
        rw [greenWeight_def]
        exact Finset.sum_eq_zero fun t ht ↦ by
          exfalso; linarith [hG.level_le_lastIdx t, (Finset.mem_filter.mp ht).2]
      refine ⟨?_, hp, hnot⟩
      rw [mem_optimalPrices_interior_iff hE hG hp, hgw]
      refine ⟨by linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)], ?_⟩
      linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)]
where
  fun_pos_iff {s : Fin S} : 0 < s.1 ↔ s ≠ hG.firstIdx := by
    rw [ne_eq, Fin.ext_iff]
    exact Nat.pos_iff_ne_zero

/-! ### 2. Complete Closed-Interval `Q(λ^DA)` Across Step Prices and Slopes -/

private lemma min_optimalPrice_ge_of_lt_level {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {p lamDA : ℝ} {s : Fin S}
    (hp : p < G.level s) (hlam : lamDA ∈ optimalPrices E G p) :
    stepPrice E G s ≤ lamDA := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  have hp_icc := ((mem_optimalPrices_kkt_iff hE hG p lamDA).mp hlam).1
  have hsub : Finset.univ.filter (fun i ↦ s ≤ i) ⊆ Finset.univ.filter (fun i ↦ p < G.level i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hp (hG.strictMono_level.monotone hi)
  have hle_sum : ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i ≤ greenWeight G p := by
    rw [greenWeight_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hG.prob_nonneg i
  have hbase : E.grayValue + E.greenSlope * greenWeight G p ≤ lamDA := by
    rcases eq_or_lt_of_le hp_icc.1 with rfl | hp0
    · exact ((mem_optimalPrices_kkt_iff hE hG 0 lamDA).mp hlam).2.1 rfl
    · have hp_lt_cap : p < E.capacity := lt_of_lt_of_le hp (hG.level_le s)
      exact ((mem_optimalPrices_interior_iff hE hG ⟨hp0, hp_lt_cap⟩ lamDA).mp hlam).1
  rw [stepPrice_def]
  nlinarith

private lemma max_optimalPrice_le_of_level_lt {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {p lamDA : ℝ} {s : Fin S}
    (hp : G.level s < p) (hlam : lamDA ∈ optimalPrices E G p) :
    lamDA ≤ if hnext : s.1 + 1 < S then stepPrice E G ⟨s.1 + 1, hnext⟩ else E.grayValue := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  have hp_icc := ((mem_optimalPrices_kkt_iff hE hG p lamDA).mp hlam).1
  have hup : lamDA ≤ E.grayValue + E.greenSlope * (greenWeight G p + resWeight G p) := by
    rcases eq_or_lt_of_le hp_icc.2 with rfl | hp_lt_cap
    · have hgw0 : greenWeight G E.capacity = 0 := by
        rw [greenWeight_def]
        exact Finset.sum_eq_zero fun t ht ↦
          absurd (hG.level_le t) (not_le.mpr (Finset.mem_filter.mp ht).2)
      rw [hgw0, zero_add]
      exact ((mem_optimalPrices_kkt_iff hE hG E.capacity lamDA).mp hlam).2.2.2 rfl
    · have hp0 : 0 < p := lt_of_le_of_lt (hG.level_nonneg s) hp
      exact ((mem_optimalPrices_interior_iff hE hG ⟨hp0, hp_lt_cap⟩ lamDA).mp hlam).2
  split_ifs with hnext
  · have hsub : Finset.univ.filter (fun i ↦ p < G.level i) ∪
        Finset.univ.filter (fun i ↦ p = G.level i) ⊆
        Finset.univ.filter (fun i : Fin S ↦ (⟨s.1 + 1, hnext⟩ : Fin S) ≤ i) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hsi : s < i := hG.strictMono_level.lt_iff_lt.mp (by rcases hi with h | h <;> linarith)
      change s.1 + 1 ≤ i.1
      exact hsi
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ p < G.level i)
        (Finset.univ.filter fun i ↦ p = G.level i) := by
      rw [Finset.disjoint_left]; intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith
    have hle_sum : greenWeight G p + resWeight G p ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin S ↦ (⟨s.1 + 1, hnext⟩ : Fin S) ≤ i), G.prob i := by
      rw [greenWeight_def, resWeight_def, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hG.prob_nonneg i
    rw [stepPrice_def]
    nlinarith
  · have hw0 : greenWeight G p + resWeight G p = 0 := by
      have hgw0 : greenWeight G p = 0 := by
        rw [greenWeight_def]
        exact Finset.sum_eq_zero fun i hi ↦ by
          exfalso
          have hle_s : i ≤ s := by change i.1 ≤ s.1; omega
          linarith [hG.strictMono_level.monotone hle_s, (Finset.mem_filter.mp hi).2]
      have hrw0 : resWeight G p = 0 := by
        rw [resWeight_def]
        exact Finset.sum_eq_zero fun i hi ↦ by
          exfalso
          have hle_s : i ≤ s := by change i.1 ≤ s.1; omega
          linarith [hG.strictMono_level.monotone hle_s, (Finset.mem_filter.mp hi).2]
      rw [hgw0, hrw0, add_zero]
    rw [hw0, mul_zero, add_zero] at hup
    exact hup

/-- Complete closed-interval characterization of `Q(λ^DA)` at step prices `stepPrice E G s`. -/
theorem optimalQuantities_stepPrice_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (s : Fin S) :
    optimalQuantities E G (stepPrice E G s) =
      Set.Icc (if h0 : s.1 = 0 then 0 else G.level ⟨s.1 - 1, by omega⟩) (G.level s) := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  ext p
  rw [mem_optimalQuantities_iff_mem_optimalPrices, Set.mem_Icc]
  constructor
  · intro hlam
    refine ⟨?_, ?_⟩
    · split_ifs with h0
      · exact ((mem_optimalPrices_kkt_iff hE hG p _).mp hlam).1.1
      · by_contra hlt
        let sp : Fin S := ⟨s.1 - 1, by omega⟩
        have hlt' : p < G.level sp := not_le.mp hlt
        have hs_lt : sp < s := by simp [sp, Fin.lt_def]; omega
        have hle := min_optimalPrice_ge_of_lt_level hE hG hlt' hlam
        exact absurd (stepPrice_strictAnti hE hG hs_lt) (not_lt.mpr hle)
    · by_contra hlt
      have hgt : G.level s < p := not_le.mp hlt
      have hle := max_optimalPrice_le_of_level_lt hE hG hgt hlam
      split_ifs at hle with hnext
      · have hs_lt : s < ⟨s.1 + 1, hnext⟩ := by simp [Fin.lt_def]
        exact absurd (stepPrice_strictAnti hE hG hs_lt) (not_lt.mpr hle)
      · exact absurd (grayValue_lt_stepPrice hE hG s) (not_lt.mpr hle)
  · rintro ⟨hp_lo, hp_hi⟩
    have hp_icc : p ∈ Set.Icc 0 E.capacity := by
      refine ⟨?_, hp_hi.trans (hG.level_le s)⟩
      split_ifs at hp_lo with h0
      · exact hp_lo
      · exact (hG.level_nonneg _).trans hp_lo
    rw [mem_optimalPrices_kkt_iff hE hG]
    have hgw_le : greenWeight G p ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := by
      rw [greenWeight_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hG.prob_nonneg i
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot
      have hlt_s : i < s := lt_of_not_ge hnot
      split_ifs at hp_lo with h0
      · omega
      · have hle_sp : i ≤ ⟨s.1 - 1, by omega⟩ := by change i.1 ≤ s.1 - 1; omega
        linarith [hG.strictMono_level.monotone hle_sp]
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i ≤
        greenWeight G p + resWeight G p := by
      rw [sum_filter_le_eq_greenWeight_add_resWeight hG s]
      rcases eq_or_lt_of_le hp_hi with rfl | hlt
      · exact le_rfl
      · linarith [greenWeight_add_resWeight_le_of_lt hG hlt, resWeight_nonneg hG p]
    refine ⟨hp_icc, ?_, ?_, ?_⟩
    · intro rfl
      rw [stepPrice_def]
      have hgw_le' : greenWeight G 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := by
        simpa using hgw_le
      nlinarith
    · intro _
      rw [stepPrice_def]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hpcap
      have hle : G.level s = E.capacity := le_antisymm (hG.level_le s) (hpcap ▸ hp_hi)
      have hrw : resWeight G E.capacity =
          ∑ i ∈ Finset.univ.filter (fun i ↦ s ≤ i), G.prob i := by
        rw [← hle, sum_filter_le_eq_greenWeight_add_resWeight hG s, hle]
        have hgw0 : greenWeight G E.capacity = 0 := by
          rw [greenWeight_def]
          exact Finset.sum_eq_zero fun t ht ↦
            absurd (hG.level_le t) (not_le.mpr (Finset.mem_filter.mp ht).2)
        rw [hgw0, zero_add]
      rw [stepPrice_def, hrw]

/-- Complete closed-interval characterization of `Q(λ^gray)`. -/
theorem optimalQuantities_grayValue_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) :
    optimalQuantities E G E.grayValue = Set.Icc (G.level hG.lastIdx) E.capacity := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  ext p
  rw [mem_optimalQuantities_iff_mem_optimalPrices, Set.mem_Icc]
  constructor
  · intro hlam
    refine ⟨?_, ((mem_optimalPrices_kkt_iff hE hG p _).mp hlam).1.2⟩
    by_contra hlt
    have hle := min_optimalPrice_ge_of_lt_level hE hG (not_le.mp hlt) hlam
    exact absurd (grayValue_lt_stepPrice hE hG hG.lastIdx) (not_lt.mpr hle)
  · rintro ⟨hp_lo, hp_hi⟩
    have hp_icc : p ∈ Set.Icc 0 E.capacity := ⟨(hG.level_nonneg hG.lastIdx).trans hp_lo, hp_hi⟩
    have hgw0 : greenWeight G p = 0 := by
      rw [greenWeight_def]
      exact Finset.sum_eq_zero fun t ht ↦ by
        exfalso; linarith [hG.level_le_lastIdx t, (Finset.mem_filter.mp ht).2]
    rw [mem_optimalPrices_kkt_iff hE hG]
    refine ⟨hp_icc, ?_, ?_, ?_⟩
    · intro hp0
      rw [hp0] at hgw0
      rw [hgw0]; linarith
    · intro _
      rw [hgw0]
      exact ⟨by linarith, by linarith [mul_nonneg hSlope.le (resWeight_nonneg hG p)]⟩
    · intro _
      linarith [mul_nonneg hSlope.le (resWeight_nonneg hG E.capacity)]

/-- Strict interior price characterization: for `λ^DA` strictly between consecutive step prices,
`Q(λ^DA)` is a singleton `{P^RES_s}`. -/
theorem optimalQuantities_between_stepPrice_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (s : Fin S) {lamDA : ℝ}
    (hlo : (if hnext : s.1 + 1 < S then stepPrice E G ⟨s.1 + 1, hnext⟩ else E.grayValue) <
      lamDA)
    (hhi : lamDA < stepPrice E G s) :
    optimalQuantities E G lamDA = {G.level s} := by
  have hSlope := Electrolyzer.greenSlope_pos hE
  ext p
  rw [mem_optimalQuantities_iff_mem_optimalPrices, Set.mem_singleton_iff]
  constructor
  · intro hlam
    have h1 : G.level s ≤ p := by
      by_contra hlt
      have hlt' : p < G.level s := not_le.mp hlt
      exact absurd hhi (not_lt.mpr (min_optimalPrice_ge_of_lt_level hE hG hlt' hlam))
    have h2 : p ≤ G.level s := by
      by_contra hlt
      have hgt' : G.level s < p := not_le.mp hlt
      have hle := max_optimalPrice_le_of_level_lt hE hG hgt' hlam
      linarith
    exact le_antisymm h2 h1
  · rintro rfl
    rw [mem_optimalPrices_kkt_iff hE hG]
    have hp_icc : G.level s ∈ Set.Icc 0 E.capacity := ⟨hG.level_nonneg s, hG.level_le s⟩
    have hgw_eq : greenWeight G (G.level s) =
        if hnext : s.1 + 1 < S then
          ∑ i ∈ Finset.univ.filter (fun i : Fin S ↦ (⟨s.1 + 1, hnext⟩ : Fin S) ≤ i), G.prob i
        else 0 := by
      rw [greenWeight_def]
      split_ifs with hnext
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG.strictMono_level.lt_iff_lt]
        change s.1 < i.1 ↔ s.1 + 1 ≤ i.1
        omega
      · exact Finset.sum_eq_zero fun i hi ↦ by
          exfalso
          have hsi : s.1 < i.1 :=
            hG.strictMono_level.lt_iff_lt.mp (Finset.mem_filter.mp hi).2
          omega
    have hlo_bnd : E.grayValue + E.greenSlope * greenWeight G (G.level s) < lamDA := by
      rw [hgw_eq]
      split_ifs at hlo ⊢ with hnext
      · rwa [stepPrice_def] at hlo
      · linarith
    have hhi_bnd : lamDA <
        E.grayValue + E.greenSlope * (greenWeight G (G.level s) + resWeight G (G.level s)) := by
      rwa [← sum_filter_le_eq_greenWeight_add_resWeight hG s, ← stepPrice_def]
    refine ⟨hp_icc, ?_, ?_, ?_⟩
    · intro h0; rw [h0] at hlo_bnd; exact hlo_bnd.le
    · intro _; exact ⟨hlo_bnd.le, hhi_bnd.le⟩
    · intro hcap
      have hs_le : s ≤ hG.lastIdx := Nat.le_sub_one_of_lt s.isLt
      have hs_last : s = hG.lastIdx := le_antisymm hs_le
        (hG.strictMono_level.le_iff_le.mp (le_trans (hG.level_le hG.lastIdx) hcap.symm.le))
      have hgw0 : greenWeight G E.capacity = 0 := by
        rw [← hcap, hgw_eq]
        split_ifs with hnext
        · exfalso; rw [hs_last] at hnext; change (S - 1) + 1 < S at hnext; omega
        · rfl
      rw [hcap] at hhi_bnd
      rw [hgw0, zero_add] at hhi_bnd
      exact hhi_bnd.le

/-! ### 3. Discrete Scenario Measure, Empirical CDF Bridge, and Step Count -/

/-- Discrete probability measure on `ℝ` induced by scenario levels `P^RES_s` and weights `ρ_s`. -/
noncomputable def scenarioMeasure {S : ℕ} (G : GreenScenarios S) : Measure ℝ :=
  ∑ s : Fin S, ENNReal.ofReal (G.prob s) • Measure.dirac (G.level s)

/-- Definitional unfolding of `scenarioMeasure`. -/
theorem scenarioMeasure_def {S : ℕ} (G : GreenScenarios S) :
    scenarioMeasure G = ∑ s : Fin S, ENNReal.ofReal (G.prob s) • Measure.dirac (G.level s) :=
  rfl

/-- `scenarioMeasure G` is a Borel probability measure on `ℝ` under `G.IsOrderedDist cap`. -/
theorem isProbabilityMeasure_scenarioMeasure {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : IsProbabilityMeasure (scenarioMeasure G) := by
  refine ⟨?_⟩
  rw [scenarioMeasure_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hG.prob_nonneg s), hG.sum_prob, ENNReal.ofReal_one]

/-- Exact evaluation of `ProbabilityTheory.cdf (scenarioMeasure G) q` as the summed probability of
scenarios with `P^RES_s ≤ q`. -/
theorem cdf_scenarioMeasure {S : ℕ} {G : GreenScenarios S} {cap : ℝ} (hG : G.IsOrderedDist cap)
    (q : ℝ) :
    ProbabilityTheory.cdf (scenarioMeasure G) q =
      ∑ s ∈ Finset.univ.filter (fun s ↦ G.level s ≤ q), G.prob s := by
  classical
  have : IsProbabilityMeasure (scenarioMeasure G) := isProbabilityMeasure_scenarioMeasure hG
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, scenarioMeasure_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [ENNReal.toReal_sum]
  · have hterm : ∀ a : Fin S,
        (if G.level a ≤ q then ENNReal.ofReal (G.prob a) else 0).toReal =
          if G.level a ≤ q then G.prob a else 0 := fun a ↦ by
      split_ifs <;> simp [hG.prob_nonneg a]
    simp_rw [hterm, ← Finset.sum_filter]
  · intro s _; split_ifs <;> simp

/-- Under uniform weights `ρ_s = S⁻¹` (`0 < S`), `ProbabilityTheory.cdf (scenarioMeasure G)` agrees
with `ProbabilityTheory.empiricalCdfOfFintype G.level` (`PaperLib`). -/
theorem cdf_scenarioMeasure_eq_empiricalCdfOfFintype {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (hunif : ∀ s : Fin S, G.prob s = (S : ℝ)⁻¹) (q : ℝ) :
    ProbabilityTheory.cdf (scenarioMeasure G) q =
      have : Nonempty (Fin S) := hG.nonempty_fin
      ProbabilityTheory.empiricalCdfOfFintype G.level q := by
  classical
  have : Nonempty (Fin S) := hG.nonempty_fin
  rw [cdf_scenarioMeasure hG q, ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hL : ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q), G.prob s =
      (S : ℝ)⁻¹ * ↑(Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q)).card := by
    simp_rw [hunif, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hR : ∑ i : Fin S, (Set.Iic q).indicator (1 : ℝ → ℝ) (G.level i) =
      ↑(Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin S ↦ G.level s ≤ q)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q),
        (Set.Iic q).indicator (1 : ℝ → ℝ) (G.level i) =
        ↑(Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q)).card := by
      rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun s : Fin S ↦ ¬ G.level s ≤ q),
        (Set.Iic q).indicator (1 : ℝ → ℝ) (G.level i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, add_zero]
  rw [hL, hR]

/-- Empirical / scenario bid-price curve `price(q) = η (π^gray + π^green (1 - F̂_S(q)))`. -/
noncomputable def discreteBidPrice {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (q : ℝ) : ℝ :=
  E.efficiency *
    (E.grayPrice + E.greenBonus * (1 - ProbabilityTheory.cdf (scenarioMeasure G) q))

/-- Definitional unfolding of `discreteBidPrice`. -/
theorem discreteBidPrice_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (q : ℝ) :
    discreteBidPrice E G q =
      E.efficiency *
        (E.grayPrice + E.greenBonus * (1 - ProbabilityTheory.cdf (scenarioMeasure G) q)) :=
  rfl

/-- Equivalence between `discreteBidPrice` and the green-scenario weight formula
`η π^gray + η π^green ∑_{q < P^RES_s} ρ_s`. -/
theorem discreteBidPrice_eq_gray_add_greenSlope {S : ℕ} (E : Electrolyzer) {G : GreenScenarios S}
    {cap : ℝ} (hG : G.IsOrderedDist cap) (q : ℝ) :
    discreteBidPrice E G q = E.grayValue + E.greenSlope * greenWeight G q := by
  classical
  rw [discreteBidPrice_def, cdf_scenarioMeasure hG q, greenWeight_def,
    Electrolyzer.grayValue_def, Electrolyzer.greenSlope_def]
  have hpart : ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q), G.prob s +
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ q < G.level s), G.prob s = 1 := by
    have hfilt : Finset.univ.filter (fun s : Fin S ↦ ¬ G.level s ≤ q) =
        Finset.univ.filter (fun s : Fin S ↦ q < G.level s) := by
      ext s; simp [not_le]
    rw [← hfilt, Finset.sum_filter_add_sum_filter_not, hG.sum_prob]
  have hsub : 1 - ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ q), G.prob s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ q < G.level s), G.prob s := by linarith
  rw [hsub]
  ring

/-- `discreteBidPrice E G` is antitone (non-increasing) on `ℝ`. -/
theorem antitone_discreteBidPrice {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    (G : GreenScenarios S) : Antitone (discreteBidPrice E G) := by
  intro q₁ q₂ hq
  rw [discreteBidPrice_def, discreteBidPrice_def]
  have hcdf := ProbabilityTheory.monotone_cdf (scenarioMeasure G) hq
  have hsub : 1 - ProbabilityTheory.cdf (scenarioMeasure G) q₂ ≤
      1 - ProbabilityTheory.cdf (scenarioMeasure G) q₁ := by linarith
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left hsub hE.greenBonus_pos.le]) hE.efficiency_pos.le

/-- For every interior quantity `q ∈ (0, P^h)`, the bid price `discreteBidPrice E G q` belongs to
`optimalPrices E G q`. -/
theorem discreteBidPrice_mem_optimalPrices {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 E.capacity) :
    discreteBidPrice E G q ∈ optimalPrices E G q := by
  rw [mem_optimalPrices_interior_iff hE hG hq, discreteBidPrice_eq_gray_add_greenSlope E hG q]
  refine ⟨le_rfl, ?_⟩
  linarith [mul_nonneg (Electrolyzer.greenSlope_pos hE).le (resWeight_nonneg hG q)]

/-- Number of distinct positive-length horizontal steps of the bid curve over `(0, P^h)`. -/
noncomputable def horizontalStepCount {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) : ℕ :=
  (Finset.univ.filter (fun s : Fin S ↦ 0 < G.level s ∧ G.level s < E.capacity)).card + 1

/-- Exact step-count characterization (`horizontalStepCount = #{0 < P^RES_s < P^h} + 1`),
specializing to `S + 1` when `0 < P_1` and `P_S < P^h`, and dropping by 1 at `P_1 = 0` or
`P_S = P^h`. -/
theorem horizontalStepCount_eq {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) :
    horizontalStepCount E G =
      S + 1 - (if G.level hG.firstIdx = 0 then 1 else 0) -
        (if G.level hG.lastIdx = E.capacity then 1 else 0) := by
  rw [horizontalStepCount]
  have hsub1 : (Finset.univ.filter fun s : Fin S ↦ 0 < G.level s ∧ G.level s < E.capacity) =
      (Finset.univ \
        ((if G.level hG.firstIdx = 0 then {hG.firstIdx} else ∅) ∪
          (if G.level hG.lastIdx = E.capacity then {hG.lastIdx} else ∅))) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hs0, hscap⟩
      push Not
      refine ⟨?_, ?_⟩
      · split_ifs with hfirst
        · intro hs_mem
          rw [Finset.mem_singleton] at hs_mem
          rw [hs_mem, hfirst] at hs0
          exact lt_irrefl 0 hs0
        · simp
      · split_ifs with hlast
        · intro hs_mem
          rw [Finset.mem_singleton] at hs_mem
          rw [hs_mem, hlast] at hscap
          exact lt_irrefl _ hscap
        · simp
    · intro hnot
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hs0 : G.level s = 0 := le_antisymm (not_lt.mp hle) (hG.level_nonneg s)
        have hf0 : G.level hG.firstIdx = 0 :=
          le_antisymm (hs0 ▸ hG.firstIdx_level_le s) (hG.level_nonneg hG.firstIdx)
        have hseq : s = hG.firstIdx := hG.strictMono_level.injective (hs0.trans hf0.symm)
        apply hnot
        left
        simp [hf0, hseq]
      · by_contra hge
        have hsc : G.level s = E.capacity := le_antisymm (hG.level_le s) (not_lt.mp hge)
        have hle_last := hG.level_le_lastIdx s
        rw [hsc] at hle_last
        have hlc : G.level hG.lastIdx = E.capacity :=
          le_antisymm (hG.level_le hG.lastIdx) hle_last
        have hseq : s = hG.lastIdx := hG.strictMono_level.injective (hsc.trans hlc.symm)
        apply hnot
        right
        simp [hlc, hseq]
  have hdisj : Disjoint
      (if G.level hG.firstIdx = 0 then ({hG.firstIdx} : Finset (Fin S)) else ∅)
      (if G.level hG.lastIdx = E.capacity then ({hG.lastIdx} : Finset (Fin S)) else ∅) := by
    split_ifs with hfirst hlast
    · simp only [Finset.disjoint_singleton_left, Finset.mem_singleton]
      intro heq
      have hlt : (0 : ℝ) < E.capacity := hE.capacity_pos
      linarith [congrArg G.level heq]
    · simp
    · simp
    · simp
  rw [hsub1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj]
  have hle_sum :
      (if G.level hG.firstIdx = 0 then ({hG.firstIdx} : Finset (Fin S)) else ∅).card +
        (if G.level hG.lastIdx = E.capacity then ({hG.lastIdx} : Finset (Fin S)) else ∅).card ≤
      S := by
    have hcard := Finset.card_le_univ
      ((if G.level hG.firstIdx = 0 then ({hG.firstIdx} : Finset (Fin S)) else ∅) ∪
        (if G.level hG.lastIdx = E.capacity then ({hG.lastIdx} : Finset (Fin S)) else ∅))
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
    exact hcard
  by_cases h1 : G.level hG.firstIdx = 0 <;> by_cases h2 : G.level hG.lastIdx = E.capacity <;>
    simp only [h1, h2, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hle_sum ⊢ <;>
    omega

end Papers.arxiv_2507_20702
