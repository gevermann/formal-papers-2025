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

public import Papers.arxiv_2507_20702.ContinuousCDFAndProperties

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Market Sensitivity, KNN Scenario Generation, Merit-Order Impact, and Case Study Witnesses

Formalizes the remaining mathematical results of `arXiv:2507.20702`:
- Price interest-range invariance outside `[λ^gray, λ^green]` (`03_Results.tex`, line 14).
- Comparative statics with respect to the gray hydrogen price `π^gray` and green subsidy `π^green`,
  including monotone shift of optimal quantities via increasing differences, gray-price share
  attenuation, and `O(π^green)` upper bound on imperfect-information profit regret
  (`03_Results.tex`, Section 2.5.2, lines 261–281).
- Wind forecast error (`03_Results.tex`, eq. (3), line 36), K-nearest neighbors (KNN) scenario
  generation (`appendix.tex`, lines 10–41), and its `N = 1` equivalence to the point forecast
  (`03_Results.tex`, line 239).
- Merit-order clearing-price monotonicity under electrolyzer market impact (`03_Results.tex`,
  Section 2.5.3, lines 284–301).
- Concrete intended-domain witnesses (`dk1Electrolyzer`, `fig4Electrolyzer`, `fig4Scenarios`) and
  formal counterexamples supporting `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2507_20702.optimalQuantities_eq_zero_of_greenValue_lt`,
  `Papers.arxiv_2507_20702.optimalQuantities_eq_cap_of_lt_grayValue`,
  `Papers.arxiv_2507_20702.optimalQuantities_eq_of_notMem_interestRange`.
- `Papers.arxiv_2507_20702.withGrayPrice`, `withGreenBonus`,
  `Papers.arxiv_2507_20702.optimalQuantities_mono_grayPrice`,
  `Papers.arxiv_2507_20702.realizedProfit_regret_le_greenSlope`.
- `Papers.arxiv_2507_20702.forecastError`, `perUnitError`,
  `Papers.arxiv_2507_20702.perUnitError_eq_forecastError_div`,
  `Papers.arxiv_2507_20702.IsKNNSubset`, `exists_isKNNSubset`,
  `knnScenarios`, `knnScenarios_one_eq_pointScenario`.
- `Papers.arxiv_2507_20702.meritOrder_clearingPrice_mono`.
- `Papers.arxiv_2507_20702.dk1Electrolyzer`, `fig4Electrolyzer`, `fig4Scenarios`,
  `erratum_lp_feasible_neg_gamma`, `erratum_stepPrice_endpoints_optimal`,
  `erratum_zero_first_scenario_stepCount`.

## Source correspondence

Formalizes `03_Results.tex` Section 2.1 (line 14, eq. (3) at line 36), Section 2.5.1–2.5.3
(lines 235–302),
`Figures/illustration_of_curves.tex` (`Figure 4`),
`Tables/case_study_base.tex` (`Table 2`), and
`appendix.tex` (Appendix A, lines 1–41) of
`arXiv:2507.20702`.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2507_20702

/-! ### 1. Price Interest Range Invariance -/

/-- Above `λ^green`, every admissible scenario distribution produces the same optimal zero bid
`Q(λ^DA) = {0}`. -/
theorem optimalQuantities_eq_zero_of_greenValue_lt {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {lamDA : ℝ}
    (hlam : E.greenValue < lamDA) :
    optimalQuantities E G lamDA = {0} := by
  ext p
  rw [mem_optimalQuantities_iff_mem_optimalPrices, Set.mem_singleton_iff]
  constructor
  · intro hp_lam
    have hp_icc := ((mem_optimalPrices_kkt_iff hE hG p lamDA).mp hp_lam).1
    by_contra hp0
    have hp_pos : 0 < p := lt_of_le_of_ne hp_icc.1 (Ne.symm hp0)
    have hSlope := Electrolyzer.greenSlope_pos hE
    have hgw_le1 : greenWeight G p + resWeight G p ≤ 1 := by
      have hsub := greenWeight_add_resWeight_le_of_lt hG hp_pos
      have hgw0 : greenWeight G 0 ≤ 1 := by
        rw [greenWeight_def, ← hG.sum_prob]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s _ _ ↦ hG.prob_nonneg s
      exact hsub.trans hgw0
    have hup : lamDA ≤ E.greenValue := by
      rw [Electrolyzer.greenValue_eq_grayValue_add]
      rcases eq_or_lt_of_le hp_icc.2 with rfl | hp_cap
      · have hk := ((mem_optimalPrices_kkt_iff hE hG E.capacity lamDA).mp hp_lam).2.2.2 rfl
        have hgw0 : greenWeight G E.capacity = 0 := by
          rw [greenWeight_def]
          exact Finset.sum_eq_zero fun s hs ↦
            absurd (hG.level_le s) (not_le.mpr (Finset.mem_filter.mp hs).2)
        rw [hgw0, zero_add] at hgw_le1
        nlinarith [hgw_le1]
      · have hk := (mem_optimalPrices_interior_iff hE hG ⟨hp_pos, hp_cap⟩ lamDA).mp hp_lam
        nlinarith [hk.2, hgw_le1]
    linarith
  · rintro rfl
    rw [optimalPrices_zero_eq hE hG]
    split_ifs with hfirst
    · rw [Set.mem_Ici]
      have hgp : E.grayValue + E.greenSlope * (1 - G.prob hG.firstIdx) ≤ E.greenValue := by
        rw [Electrolyzer.greenValue_eq_grayValue_add]
        nlinarith [Electrolyzer.greenSlope_pos hE, hG.prob_pos hG.firstIdx]
      exact hgp.trans hlam.le
    · exact hlam.le

/-- Below `λ^gray`, every admissible scenario distribution produces the same optimal full-capacity
bid `Q(λ^DA) = {P^h}`. -/
theorem optimalQuantities_eq_cap_of_lt_grayValue {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {lamDA : ℝ}
    (hlam : lamDA < E.grayValue) :
    optimalQuantities E G lamDA = {E.capacity} := by
  ext p
  rw [mem_optimalQuantities_iff_mem_optimalPrices, Set.mem_singleton_iff]
  constructor
  · intro hp_lam
    have hp_icc := ((mem_optimalPrices_kkt_iff hE hG p lamDA).mp hp_lam).1
    by_contra hpcap
    have hp_lt : p < E.capacity := lt_of_le_of_ne hp_icc.2 hpcap
    have hSlope := Electrolyzer.greenSlope_pos hE
    have hlo : E.grayValue ≤ lamDA := by
      rcases eq_or_lt_of_le hp_icc.1 with rfl | hp_pos
      · have hk := ((mem_optimalPrices_kkt_iff hE hG 0 lamDA).mp hp_lam).2.1 rfl
        nlinarith [greenWeight_nonneg hG 0]
      · have hk := (mem_optimalPrices_interior_iff hE hG ⟨hp_pos, hp_lt⟩ lamDA).mp hp_lam
        nlinarith [hk.1, greenWeight_nonneg hG p]
    linarith
  · rintro rfl
    rw [optimalPrices_cap_eq hE hG]
    split_ifs with hlast
    · rw [Set.mem_Iic]
      nlinarith [Electrolyzer.greenSlope_pos hE, hG.prob_pos hG.lastIdx]
    · exact hlam.le

/-- Interest-range invariance: for any day-ahead price outside `[λ^gray, λ^green]`, any two
admissible green-signal distributions yield identical optimal bid sets. -/
theorem optimalQuantities_eq_of_notMem_interestRange {S₁ S₂ : ℕ} {E : Electrolyzer}
    (hE : E.IsPositive) {G₁ : GreenScenarios S₁} {G₂ : GreenScenarios S₂}
    (hG₁ : G₁.IsOrderedDist E.capacity) (hG₂ : G₂.IsOrderedDist E.capacity) {lamDA : ℝ}
    (hnot : lamDA ∉ Set.Icc E.grayValue E.greenValue) :
    optimalQuantities E G₁ lamDA = optimalQuantities E G₂ lamDA := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · rw [optimalQuantities_eq_cap_of_lt_grayValue hE hG₁ hlt,
      optimalQuantities_eq_cap_of_lt_grayValue hE hG₂ hlt]
  · rw [optimalQuantities_eq_zero_of_greenValue_lt hE hG₁ hgt,
      optimalQuantities_eq_zero_of_greenValue_lt hE hG₂ hgt]

/-! ### 2. Comparative Statics wrt `π^gray` and `π^green` -/

/-- Electrolyzer obtained by replacing the gray-hydrogen price `π^gray` with `g`. -/
def withGrayPrice (E : Electrolyzer) (g : ℝ) : Electrolyzer :=
  { E with grayPrice := g }

/-- Definitional unfolding of `withGrayPrice`. -/
theorem withGrayPrice_def (E : Electrolyzer) (g : ℝ) :
    withGrayPrice E g = { E with grayPrice := g } := rfl

/-- Electrolyzer obtained by replacing the green-hydrogen subsidy `π^green` with `b`. -/
def withGreenBonus (E : Electrolyzer) (b : ℝ) : Electrolyzer :=
  { E with greenBonus := b }

/-- Definitional unfolding of `withGreenBonus`. -/
theorem withGreenBonus_def (E : Electrolyzer) (b : ℝ) :
    withGreenBonus E b = { E with greenBonus := b } := rfl

@[simp]
theorem grayValue_withGrayPrice (E : Electrolyzer) (g : ℝ) :
    (withGrayPrice E g).grayValue = E.efficiency * g := rfl

@[simp]
theorem greenValue_withGrayPrice (E : Electrolyzer) (g : ℝ) :
    (withGrayPrice E g).greenValue = E.efficiency * (g + E.greenBonus) := rfl

@[simp]
theorem greenSlope_withGrayPrice (E : Electrolyzer) (g : ℝ) :
    (withGrayPrice E g).greenSlope = E.greenSlope := rfl

@[simp]
theorem grayValue_withGreenBonus (E : Electrolyzer) (b : ℝ) :
    (withGreenBonus E b).grayValue = E.grayValue := rfl

@[simp]
theorem greenSlope_withGreenBonus (E : Electrolyzer) (b : ℝ) :
    (withGreenBonus E b).greenSlope = E.efficiency * b := rfl

/-- Increasing `π^gray` shifts the interest range `[λ^gray, λ^green]` upward with invariant width
`η · π^green`, raises every bid price, and reduces the relative green-bonus share
`π^green / (π^gray + π^green)`. -/
theorem grayPrice_comparative_statics {E : Electrolyzer} (hE : E.IsPositive)
    {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg : g₁ < g₂) {S : ℕ} (G : GreenScenarios S) (q : ℝ) :
    (withGrayPrice E g₁).grayValue < (withGrayPrice E g₂).grayValue ∧
    (withGrayPrice E g₁).greenValue < (withGrayPrice E g₂).greenValue ∧
    (withGrayPrice E g₂).greenValue - (withGrayPrice E g₂).grayValue =
      (withGrayPrice E g₁).greenValue - (withGrayPrice E g₁).grayValue ∧
    discreteBidPrice (withGrayPrice E g₁) G q <
      discreteBidPrice (withGrayPrice E g₂) G q ∧
    E.greenBonus / (g₂ + E.greenBonus) < E.greenBonus / (g₁ + E.greenBonus) := by
  have hη := hE.efficiency_pos
  have hgb := hE.greenBonus_pos
  simp only [grayValue_withGrayPrice, greenValue_withGrayPrice, discreteBidPrice_def]
  simp only [withGrayPrice]
  refine ⟨mul_lt_mul_of_pos_left hg hη, mul_lt_mul_of_pos_left (by linarith) hη, ?_, ?_, ?_⟩
  · ring
  · exact mul_lt_mul_of_pos_left (by linarith) hη
  · exact div_lt_div_of_pos_left hgb (by linarith) (by linarith)

/-- Monotone shift of optimal quantities with respect to `π^gray`: by strict increasing differences
of expected profit `(η π^gray - λ^DA) q + ...` in `(π^gray, q)`, whenever `g₁ < g₂` (both
positive), every optimal bid `q₁` at `g₁` satisfies `q₁ ≤ q₂` for every optimal bid `q₂` at `g₂`. -/
theorem optimalQuantities_mono_grayPrice {E : Electrolyzer} (hE : E.IsPositive)
    {S : ℕ} {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {g₁ g₂ lamDA q₁ q₂ : ℝ}
    (hg₁ : 0 < g₁) (hg : g₁ < g₂)
    (hq₁ : q₁ ∈ optimalQuantities (withGrayPrice E g₁) G lamDA)
    (hq₂ : q₂ ∈ optimalQuantities (withGrayPrice E g₂) G lamDA) :
    q₁ ≤ q₂ := by
  have hE₁ : (withGrayPrice E g₁).IsPositive := ⟨hE.1, hE.2.1, hg₁, hE.2.2.2⟩
  have hE₂ : (withGrayPrice E g₂).IsPositive := ⟨hE.1, hE.2.1, hg₁.trans hg, hE.2.2.2⟩
  obtain ⟨hq₁_icc, hmax₁⟩ := (mem_optimalQuantities_iff_isMaxOn hE₁ hG lamDA q₁).mp hq₁
  obtain ⟨hq₂_icc, hmax₂⟩ := (mem_optimalQuantities_iff_isMaxOn hE₂ hG lamDA q₂).mp hq₂
  have h1 := hmax₁ hq₂_icc
  have h2 := hmax₂ hq₁_icc
  have hS₁ := (Electrolyzer.greenSlope_pos hE₁).le
  have hS₂ := (Electrolyzer.greenSlope_pos hE₂).le
  change expectedHydrogenValue (withGrayPrice E g₁) G q₂ - lamDA * q₂ ≤
    expectedHydrogenValue (withGrayPrice E g₁) G q₁ - lamDA * q₁ at h1
  change expectedHydrogenValue (withGrayPrice E g₂) G q₁ - lamDA * q₁ ≤
    expectedHydrogenValue (withGrayPrice E g₂) G q₂ - lamDA * q₂ at h2
  rw [expectedHydrogenValue_eq_gray_add_sum_min hS₁ hG.sum_prob,
    expectedHydrogenValue_eq_gray_add_sum_min hS₁ hG.sum_prob] at h1
  rw [expectedHydrogenValue_eq_gray_add_sum_min hS₂ hG.sum_prob,
    expectedHydrogenValue_eq_gray_add_sum_min hS₂ hG.sum_prob] at h2
  simp only [grayValue_withGrayPrice, greenSlope_withGrayPrice] at h1 h2
  have hdiff : 0 ≤ E.efficiency * (g₂ - g₁) * (q₂ - q₁) := by linarith
  by_contra hlt
  have hneg : q₂ - q₁ < 0 := sub_neg.mpr (not_le.mp hlt)
  have hpos : 0 < E.efficiency * (g₂ - g₁) := mul_pos hE.efficiency_pos (sub_pos.mpr hg)
  have hmul_neg := mul_neg_of_pos_of_neg hpos hneg
  linarith

/-- Sub-linear green subsidy bound on imperfect-information profit loss: the hourly profit
shortfall of any scenario-optimal schedule `q` relative to perfect information `p` is bounded above
by `2 η π^green P^h`, vanishing as `π^green → 0`. -/
theorem realizedProfit_regret_le_greenSlope {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {pRES lamDA p q : ℝ}
    (hpRES : 0 ≤ pRES)
    (hp : p ∈ optimalQuantities E (pointScenario (min pRES E.capacity)) lamDA)
    (hq : q ∈ optimalQuantities E G lamDA) :
    realizedProfit E pRES lamDA p - realizedProfit E pRES lamDA q ≤
      2 * E.greenSlope * E.capacity := by
  have hG_pt := pointScenario_isOrderedDist (le_min hpRES hE.capacity_pos.le) (min_le_right _ _)
  obtain ⟨hp_icc, _⟩ := (mem_optimalQuantities_iff_isMaxOn hE hG_pt lamDA p).mp hp
  obtain ⟨hq_icc, hmax_q⟩ := (mem_optimalQuantities_iff_isMaxOn hE hG lamDA q).mp hq
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  have hopt_q := hmax_q hp_icc
  change expectedHydrogenValue E G p - lamDA * p ≤
    expectedHydrogenValue E G q - lamDA * q at hopt_q
  rw [expectedHydrogenValue_eq_gray_add_sum_min hSlope hG.sum_prob,
    expectedHydrogenValue_eq_gray_add_sum_min hSlope hG.sum_prob] at hopt_q
  rw [realizedProfit_def, realizedProfit_def,
    hydrogenValue_eq_gray_add_min hSlope, hydrogenValue_eq_gray_add_min hSlope]
  have hmin1 : min p pRES - min q pRES ≤ E.capacity := by
    have h1 : min p pRES ≤ p := min_le_left _ _
    have h2 : 0 ≤ min q pRES := le_min hq_icc.1 hpRES
    linarith [hp_icc.2]
  have hmin2 : ∑ s, G.prob s * min q (G.level s) - ∑ s, G.prob s * min p (G.level s) ≤
      E.capacity := by
    have hsum1 : ∑ s, G.prob s * min q (G.level s) ≤ E.capacity := by
      have hle : ∑ s, G.prob s * min q (G.level s) ≤ ∑ s, G.prob s * E.capacity :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hq_icc.2) (hG.prob_nonneg s)
      rw [← Finset.sum_mul, hG.sum_prob, one_mul] at hle
      exact hle
    have hsum2 : 0 ≤ ∑ s, G.prob s * min p (G.level s) :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hG.prob_nonneg s) (le_min hp_icc.1 (hG.level_nonneg s))
    linarith
  have hcombine :
      E.greenSlope * ((min p pRES - min q pRES) +
        (∑ s, G.prob s * min q (G.level s) - ∑ s, G.prob s * min p (G.level s))) ≤
      2 * E.greenSlope * E.capacity := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add hmin1 hmin2) hSlope
    linarith
  linarith

/-! ### 3. Wind Forecast Error and K-Nearest Neighbors (KNN) Scenario Generation -/

/-- Historical index set `𝒯_t = {j | timeIdx j < t}` of past hours preceding hour `t`. -/
def pastIndices {ι : Type*} (timeIdx : ι → ℕ) (t : ℕ) : Set ι :=
  {j | timeIdx j < t}

/-- Definitional unfolding of `pastIndices`. -/
theorem pastIndices_def {ι : Type*} (timeIdx : ι → ℕ) (t : ℕ) :
    pastIndices timeIdx t = {j | timeIdx j < t} := rfl

@[simp, grind =]
theorem mem_pastIndices_iff {ι : Type*} (timeIdx : ι → ℕ) (t : ℕ) (j : ι) :
    j ∈ pastIndices timeIdx t ↔ timeIdx j < t := Iff.rfl

/-- Hourly renewable forecast error `ε_t = P̃^w_t - P̂^w_t`. -/
def forecastError {ι : Type*} (forecast realized : ι → ℝ) (t : ι) : ℝ :=
  realized t - forecast t

/-- Definitional unfolding of `forecastError`. -/
theorem forecastError_def {ι : Type*} (forecast realized : ι → ℝ) (t : ι) :
    forecastError forecast realized t = realized t - forecast t := rfl

/-- Exact recovery `P̂_t + ε_t = P̃_t`. -/
theorem forecast_add_forecastError {ι : Type*} (forecast realized : ι → ℝ) (t : ι) :
    forecast t + forecastError forecast realized t = realized t := by
  rw [forecastError_def]; ring

/-- Per-unit renewable forecast error `e_j = (P̃^RES_j - P̂^RES_j) / P̂^RES_j`. -/
noncomputable def perUnitError {ι : Type*} (forecast realized : ι → ℝ) (j : ι) : ℝ :=
  (realized j - forecast j) / forecast j

/-- Definitional unfolding of `perUnitError`. -/
theorem perUnitError_def {ι : Type*} (forecast realized : ι → ℝ) (j : ι) :
    perUnitError forecast realized j = (realized j - forecast j) / forecast j := rfl

/-- Normalization identity `e_j = ε_j / P̂_j` linking per-unit and raw wind forecast error. -/
theorem perUnitError_eq_forecastError_div {ι : Type*} (forecast realized : ι → ℝ) (j : ι) :
    perUnitError forecast realized j = forecastError forecast realized j / forecast j :=
  rfl

/-- Exact recovery `P̂_j (1 + e_j) = P̃_j` whenever `P̂_j ≠ 0`. -/
theorem forecast_mul_one_add_perUnitError {ι : Type*} {forecast realized : ι → ℝ} {j : ι}
    (hf : forecast j ≠ 0) :
    forecast j * (1 + perUnitError forecast realized j) = realized j := by
  rw [perUnitError_def, mul_add, mul_one, mul_div_cancel₀ _ hf]
  ring

/-- `K`-nearest neighbors selection criterion: `J ⊆ T` has cardinality `K` and minimizes
`∑_{j ∈ J} |P̂_j - P̂_t|` over all `K`-subsets of `T`. -/
def IsKNNSubset {ι : Type*} (forecast : ι → ℝ) (T : Finset ι) (K : ℕ) (fCurr : ℝ)
    (J : Finset ι) : Prop :=
  J ⊆ T ∧ J.card = K ∧
    ∀ J' ⊆ T, J'.card = K → ∑ j ∈ J, |forecast j - fCurr| ≤ ∑ j ∈ J', |forecast j - fCurr|

/-- Definitional unfolding of `IsKNNSubset`. -/
theorem isKNNSubset_def {ι : Type*} (forecast : ι → ℝ) (T : Finset ι) (K : ℕ) (fCurr : ℝ)
    (J : Finset ι) :
    IsKNNSubset forecast T K fCurr J = (J ⊆ T ∧ J.card = K ∧
      ∀ J' ⊆ T, J'.card = K → ∑ j ∈ J, |forecast j - fCurr| ≤ ∑ j ∈ J', |forecast j - fCurr|) :=
  rfl

@[simp, grind =]
theorem isKNNSubset_iff {ι : Type*} (forecast : ι → ℝ) (T : Finset ι) (K : ℕ) (fCurr : ℝ)
    (J : Finset ι) :
    IsKNNSubset forecast T K fCurr J ↔ (J ⊆ T ∧ J.card = K ∧
      ∀ J' ⊆ T, J'.card = K → ∑ j ∈ J, |forecast j - fCurr| ≤ ∑ j ∈ J', |forecast j - fCurr|) :=
  Iff.rfl

/-- Existence of a `K`-nearest neighbors set whenever at least `K` past hours are available. -/
theorem exists_isKNNSubset {ι : Type*} (forecast : ι → ℝ) (T : Finset ι)
    {K : ℕ} (hK : K ≤ T.card) (fCurr : ℝ) :
    ∃ J : Finset ι, IsKNNSubset forecast T K fCurr J := by
  classical
  have hne : (T.powersetCard K).Nonempty := Finset.powersetCard_nonempty.mpr hK
  obtain ⟨J, hJmem, hJmin⟩ :=
    Finset.exists_min_image (T.powersetCard K) (fun J ↦ ∑ j ∈ J, |forecast j - fCurr|) hne
  rw [Finset.mem_powersetCard] at hJmem
  exact ⟨J, hJmem.1, hJmem.2, fun J' hJ'T hJ'card ↦
    hJmin J' (Finset.mem_powersetCard.mpr ⟨hJ'T, hJ'card⟩)⟩

/-- Construct `GreenScenarios N` via the KNN error-sampling rule: the first `N - 1` levels equal
`P̂_t (1 + e_s)` and the `N`-th level equals the current point forecast `P̂_t`, each assigned equal
probability `1 / N`. -/
noncomputable def knnScenarios {N : ℕ} (fCurr : ℝ)
    (sampledErr : Fin (N - 1) → ℝ) : GreenScenarios N where
  level s := if hs : s.1 < N - 1 then fCurr * (1 + sampledErr ⟨s.1, hs⟩) else fCurr
  prob _ := (N : ℝ)⁻¹

/-- Definitional unfolding of `knnScenarios`. -/
theorem knnScenarios_def {N : ℕ} (fCurr : ℝ) (sampledErr : Fin (N - 1) → ℝ) :
    knnScenarios fCurr sampledErr =
      ⟨fun s ↦ if hs : s.1 < N - 1 then fCurr * (1 + sampledErr ⟨s.1, hs⟩) else fCurr,
       fun _ ↦ (N : ℝ)⁻¹⟩ := rfl

/-- For `N = 1`, `knnScenarios` reduces identically to `pointScenario P̂_t`. -/
theorem knnScenarios_one_eq_pointScenario (fCurr : ℝ) (sampledErr : Fin 0 → ℝ) :
    knnScenarios (N := 1) fCurr sampledErr = pointScenario fCurr := by
  ext s
  · rw [pointScenario_level]; simp [knnScenarios]
  · rw [pointScenario_prob]; simp [knnScenarios]

/-- Equal KNN weights are strictly positive and sum to `1` for every `0 < N`. -/
theorem knnScenarios_prob_pos_and_sum {N : ℕ} (hN : 0 < N) (fCurr : ℝ)
    (sampledErr : Fin (N - 1) → ℝ) :
    (∀ s : Fin N, 0 < (knnScenarios fCurr sampledErr).prob s) ∧
    (∑ s : Fin N, (knnScenarios fCurr sampledErr).prob s = 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun _ ↦ inv_pos.mpr hN_pos, ?_⟩
  simp [knnScenarios, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']

/-! ### 4. Merit-Order Market Clearing Price Impact -/

/-- Merit-order price impact monotonicity: adding non-negative electrolyzer demand `elecDemand` to
an antitone aggregate demand curve against a monotone aggregate supply curve can only shift the
market clearing price upward (`λ_old ≤ λ_new`) whenever either `supplyCurve` is strictly increasing
or `baseDemand` is strictly decreasing. -/
theorem meritOrder_clearingPrice_mono {supplyCurve baseDemand elecDemand : ℝ → ℝ}
    (hS : Monotone supplyCurve) (hD : Antitone baseDemand)
    (hstrict : StrictMono supplyCurve ∨ StrictAnti baseDemand)
    {lamOld lamNew : ℝ}
    (hOld : supplyCurve lamOld = baseDemand lamOld)
    (hNew : supplyCurve lamNew = baseDemand lamNew + elecDemand lamNew)
    (hEnn : 0 ≤ elecDemand lamNew) :
    lamOld ≤ lamNew := by
  by_contra hlt
  have hlt' : lamNew < lamOld := not_le.mp hlt
  rcases hstrict with hSs | hDs
  · have h1 : supplyCurve lamNew < supplyCurve lamOld := hSs hlt'
    have h2 : baseDemand lamOld ≤ baseDemand lamNew := hD hlt'.le
    linarith
  · have h1 : supplyCurve lamNew ≤ supplyCurve lamOld := hS hlt'.le
    have h2 : baseDemand lamOld < baseDemand lamNew := hDs hlt'
    linarith

/-- Endogenous clearing price increase can only lower realized profit relative to a fixed
price-taker clearing price. -/
theorem realizedProfit_anti_clearingPrice {E : Electrolyzer} {pRES lamOld lamNew p : ℝ}
    (hp : 0 ≤ p) (hlam : lamOld ≤ lamNew) :
    realizedProfit E pRES lamNew p ≤ realizedProfit E pRES lamOld p := by
  rw [realizedProfit_def, realizedProfit_def]
  nlinarith

/-! ### 5. DK1 Case Study & Bid-Curve Illustration Witnesses and Errata Counterexamples -/

/-- West-Denmark (DK1 2024) base case parameters: `P^h = 50 MW`, `η = 18 kg/MWh`,
`π^gray = 2 EUR/kg`, `π^green = 4 EUR/kg`. -/
def dk1Electrolyzer : Electrolyzer where
  capacity := 50
  efficiency := 18
  grayPrice := 2
  greenBonus := 4

/-- `dk1Electrolyzer` satisfies positivity and recovers `λ^gray = 36` and
`λ^green = 108 EUR/MWh`. -/
theorem dk1Electrolyzer_values :
    dk1Electrolyzer.IsPositive ∧
    dk1Electrolyzer.grayValue = 36 ∧
    dk1Electrolyzer.greenValue = 108 := by
  refine ⟨⟨by norm_num [dk1Electrolyzer], by norm_num [dk1Electrolyzer],
      by norm_num [dk1Electrolyzer], by norm_num [dk1Electrolyzer]⟩,
    ?_, ?_⟩ <;> norm_num [dk1Electrolyzer, Electrolyzer.grayValue_def, Electrolyzer.greenValue_def]

/-- Electrolyzer parameters from the bid-curve illustration (`P^h = 100`, `η = 1`, `λ^gray = 20`,
`λ^green = 60`). -/
def fig4Electrolyzer : Electrolyzer where
  capacity := 100
  efficiency := 1
  grayPrice := 20
  greenBonus := 40

/-- Equal-probability two-scenario distribution (`P^RES_1 = 25`, `P^RES_2 = 75`,
`ρ_1 = ρ_2 = 1/2`). -/
noncomputable def fig4Scenarios : GreenScenarios 2 where
  level := ![25, 75]
  prob := ![1 / 2, 1 / 2]

/-- Verification that `(fig4Electrolyzer, fig4Scenarios)` is a non-degenerate intended-domain
model with `3 = S + 1` horizontal steps. -/
theorem fig4_admissible_and_steps :
    fig4Electrolyzer.IsPositive ∧
    fig4Scenarios.IsOrderedDist fig4Electrolyzer.capacity ∧
    horizontalStepCount fig4Electrolyzer fig4Scenarios = 3 := by
  have hE : fig4Electrolyzer.IsPositive :=
    ⟨by norm_num [fig4Electrolyzer], by norm_num [fig4Electrolyzer],
      by norm_num [fig4Electrolyzer], by norm_num [fig4Electrolyzer]⟩
  have hG : fig4Scenarios.IsOrderedDist fig4Electrolyzer.capacity := by
    rw [GreenScenarios.isOrderedDist_iff]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | norm_num [fig4Scenarios]
    · intro s
      fin_cases s <;> norm_num [fig4Scenarios, fig4Electrolyzer]
    · intro s
      fin_cases s <;> norm_num [fig4Scenarios]
    · simp [fig4Scenarios]; norm_num
  refine ⟨hE, hG, ?_⟩
  rw [horizontalStepCount_eq hE hG]
  have hf0 : hG.firstIdx = (0 : Fin 2) := rfl
  have hl0 : hG.lastIdx = (1 : Fin 2) := rfl
  have hf : fig4Scenarios.level hG.firstIdx ≠ 0 := by
    rw [hf0]; norm_num [fig4Scenarios]
  have hl : fig4Scenarios.level hG.lastIdx ≠ fig4Electrolyzer.capacity := by
    rw [hl0]; norm_num [fig4Scenarios, fig4Electrolyzer]
  simp [hf, hl]

/-- Erratum counterexample for auxiliary nonnegativity in KKT feasibility: on the admissible model
`(fig4Electrolyzer, fig4Scenarios)`, `electrolyzerLP` permits negative feasible `γ_s < 0`
(nonnegativity holds only at optimality via `gamma_nonneg_of_isLPOptimal`). -/
theorem erratum_lp_feasible_neg_gamma :
    fig4Electrolyzer.IsPositive ∧
    fig4Scenarios.IsOrderedDist fig4Electrolyzer.capacity ∧
    (electrolyzerLP fig4Electrolyzer fig4Scenarios 20).IsFeasible (0, fun _ ↦ -1) ∧
    (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 < 0 := by
  obtain ⟨hE, hG, _⟩ := fig4_admissible_and_steps
  refine ⟨hE, hG, (isFeasible_electrolyzerLP_iff _ _ _ _ _).mpr ⟨fun s ↦ ?_, fun s ↦ ?_,
      le_rfl, by norm_num [fig4Electrolyzer]⟩, by norm_num⟩
  · norm_num [fig4Electrolyzer, Electrolyzer.greenValue_def]
  · fin_cases s <;> norm_num [fig4Electrolyzer, fig4Scenarios, Electrolyzer.grayValue_def,
      Electrolyzer.greenSlope_def]

/-- Erratum counterexample for endpoint inclusion at step prices: at the green step price
`λ^DA = λ^green = 60`, both endpoints `0` and `25` belong to `Q(60)`, so `Q(60) = [0, 25]`
strictly contains `Set.Ioo 0 25`. -/
theorem erratum_stepPrice_endpoints_optimal :
    fig4Electrolyzer.IsPositive ∧
    fig4Scenarios.IsOrderedDist fig4Electrolyzer.capacity ∧
    (0 : ℝ) ∈ optimalQuantities fig4Electrolyzer fig4Scenarios fig4Electrolyzer.greenValue ∧
    (25 : ℝ) ∈ optimalQuantities fig4Electrolyzer fig4Scenarios fig4Electrolyzer.greenValue ∧
    optimalQuantities fig4Electrolyzer fig4Scenarios fig4Electrolyzer.greenValue ≠
      Set.Ioo 0 25 := by
  obtain ⟨hE, hG, _⟩ := fig4_admissible_and_steps
  have heq : stepPrice fig4Electrolyzer fig4Scenarios 0 = fig4Electrolyzer.greenValue := by
    have hf : (0 : Fin 2) = hG.firstIdx := rfl
    rw [hf, stepPrice_eq_greenValue_at_first fig4Electrolyzer hG]
  have hQ : optimalQuantities fig4Electrolyzer fig4Scenarios fig4Electrolyzer.greenValue =
      Set.Icc 0 25 := by
    rw [← heq, optimalQuantities_stepPrice_eq hE hG 0]
    simp [fig4Scenarios]
  refine ⟨hE, hG, ?_, ?_, ?_⟩
  · rw [hQ]; norm_num
  · rw [hQ]; norm_num
  · intro heq_set
    have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 25 := by
      rw [← heq_set, hQ]; norm_num
    exact lt_irrefl 0 h0.1

/-- Erratum counterexample for the step count when `P_1 = 0`: with `S = 2` ordered scenarios
`0 < 50 < 100` (both strictly below `P^h = 100`), the bid curve has only `2 = S` positive-length
horizontal steps on `(0, 100)` rather than `S + 1 = 3` because `(0, P_1)` is empty when
`P_1 = 0`. -/
theorem erratum_zero_first_scenario_stepCount :
    let G0 : GreenScenarios 2 := ⟨![0, 50], ![1 / 2, 1 / 2]⟩
    fig4Electrolyzer.IsPositive ∧
    G0.IsOrderedDist fig4Electrolyzer.capacity ∧
    (Finset.univ.filter fun s : Fin 2 ↦ G0.level s < fig4Electrolyzer.capacity).card = 2 ∧
    horizontalStepCount fig4Electrolyzer G0 = 2 := by
  intro G0
  have hE := fig4_admissible_and_steps.1
  have hG : G0.IsOrderedDist fig4Electrolyzer.capacity := by
    rw [GreenScenarios.isOrderedDist_iff]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [G0]
    · intro s; fin_cases s <;> norm_num [G0, fig4Electrolyzer]
    · intro s; fin_cases s <;> norm_num [G0]
    · simp [G0]; norm_num
  have hfilt : Finset.univ.filter (fun s : Fin 2 ↦ G0.level s < fig4Electrolyzer.capacity) =
      Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases s <;> norm_num [G0, fig4Electrolyzer]
  refine ⟨hE, hG, by rw [hfilt, Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [horizontalStepCount_eq hE hG]
  have hf0 : hG.firstIdx = (0 : Fin 2) := rfl
  have hl0 : hG.lastIdx = (1 : Fin 2) := rfl
  have hf : G0.level hG.firstIdx = 0 := by
    rw [hf0]; norm_num [G0]
  have hl : G0.level hG.lastIdx ≠ fig4Electrolyzer.capacity := by
    rw [hl0]; norm_num [G0, fig4Electrolyzer]
  simp [hf, hl]

end Papers.arxiv_2507_20702
