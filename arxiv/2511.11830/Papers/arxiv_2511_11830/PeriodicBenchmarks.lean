module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_11830.MethodDefs
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Test Problem Distributions, `(R, S)` Benchmarks, and Comparisons (`arXiv:2511.11830v2`)

Formalization of the test-problem demand distributions, periodic-review `(R, S)` cost formulas,
base-stock optimization reduction, can-order policy bounds, and relative cost comparison predicates
from `minor1.tex` (`arXiv:2511.11830v2`, §6–7 and Appendix C.2).

## Main declarations

* Demand distributions & admissibility (`sec:testproblems_benchmarks`):
  `poissonMeasure_mean_var_cv`, `poisson_cv_bounds_40`, `poisson_cv_bounds_20`,
  `atkinsTwelveDimDemandRates_pos_and_poisson_cv`, `sjrpFiftyDimDemandRates_pos`,
  `negBinParams_eq_iff`, `existsUnique_negBinParams_of_mean_cv`,
  `atkinsTwelveDim_negBin_existsUnique`, `sjrpFiftyDim_negBin_existsUnique`,
  `atkinsTwelveDimCosts_admissible`, `sjrpFiftyDimCosts_admissible`.
* Periodic review `(R, S)` proposition `prop:RS` & base-stock reduction (`app:C2`):
  `prop_RS_fixedCost_zero`, `prop_RS_fixedCost_pos`, `rsDiscountedVarCost_eq`,
  `rsDiscountedStateCost_eq`, `prop_RS_itemCost`, `prop_RS_totalCost_eq`,
  `rsItemCost_eq_optimalBaseStockObj`, `rsOptimalBaseStockObj_isMinOn_iff`,
  `atkinsTwoDim_rsOptimalBaseStock_witness`.
* Can-order bounds & relative comparison predicates (`sec:computational_results`, `app:C2`):
  `canOrderLevel_mem_Icc`, `canOrderLevel_zero`, `canOrderLevel_one`, `canOrderLevel_antitone`,
  `sjrpPolicyMatches_iff_mem_Icc`, `sjrpPolicyBeats_iff_lt`,
  `sjrpPolicyMatches_mul_one_add_iff`, `sjrpPolicyBeats_mul_one_add_iff`,
  `sjrpPolicyBeats_not_matches`, `sjrpPolicy_comparison_trichotomy`,
  `twoDim_baseCase_benchmarks`, `twoDim_allInstances_match_mdp`.

## Source correspondence

* `minor1.tex` (`arXiv:2511.11830v2`): §6
  (`sec:testproblems_benchmarks`, `tab:atkins12item_description`, `tab:100dtest`), §7
  (`sec:computational_results`, `tab:2d_results`), App. C.2 (`prop:RS`, `eq:RS_ordering0`,
  `eq:RS_ordering1`, `eq:RS_inv`, `eq:optimalbasestock`, can-order level).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_11830

/-! ### Demand Distributions and Test Problem Parameters (`sec:testproblems_benchmarks`) -/

section DemandDistributions

/-- For a strictly positive Poisson rate `μ : ℝ≥0`, the real-cast Poisson distribution
has mean `μ`, variance `μ`, and coefficient of variation `1 / √μ`
(`sec:testproblems_benchmarks`). -/
theorem poissonMeasure_mean_var_cv {μ : ℝ≥0} (hμ : 0 < μ) :
    ∫ x : ℝ, x ∂((poissonMeasure μ).map (Nat.cast : ℕ → ℝ)) = μ ∧
      Var[id; (poissonMeasure μ).map (Nat.cast : ℕ → ℝ)] = μ ∧
      Real.sqrt (Var[id; (poissonMeasure μ).map (Nat.cast : ℕ → ℝ)]) /
        (∫ x : ℝ, x ∂((poissonMeasure μ).map (Nat.cast : ℕ → ℝ))) =
          1 / Real.sqrt (μ : ℝ) := by
  have hmean := TauCeti.Probability.integral_id_map_cast_poissonMeasure μ
  have hvar := TauCeti.Probability.variance_id_map_cast_poissonMeasure μ
  refine ⟨hmean, hvar, ?_⟩
  rw [hmean, hvar]
  have hμR : (0 : ℝ) < μ := hμ
  have hsq : Real.sqrt (μ : ℝ) * Real.sqrt (μ : ℝ) = μ := Real.mul_self_sqrt hμR.le
  have hsqrt_pos : 0 < Real.sqrt (μ : ℝ) := Real.sqrt_pos.mpr hμR
  rw [div_eq_div_iff hμR.ne' hsqrt_pos.ne', one_mul, hsq]

private lemma inv_sqrt_mem_Icc {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (hla : a ^ 2 * x ≤ 1) (hub : 1 ≤ b ^ 2 * x) :
    a ≤ 1 / Real.sqrt x ∧ 1 / Real.sqrt x ≤ b := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hsq_pos]
    nlinarith
  · rw [div_le_iff₀ hsq_pos]
    nlinarith [mul_nonneg hb hsq_pos.le]

/-- For annual demand rate `40`, the Poisson coefficient of variation `1 / √40` lies in
`[0.158, 0.159]` (`sec:testproblems_benchmarks`, `minor1.tex` lines 1291–1293). -/
theorem poisson_cv_bounds_40 :
    (0.158 : ℝ) ≤ 1 / Real.sqrt 40 ∧ 1 / Real.sqrt 40 ≤ 0.159 :=
  inv_sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For annual demand rate `20`, the Poisson coefficient of variation `1 / √20` lies in
`[0.223, 0.224]` (`sec:testproblems_benchmarks`, `minor1.tex` lines 1291–1293). -/
theorem poisson_cv_bounds_20 :
    (0.223 : ℝ) ≤ 1 / Real.sqrt 20 ∧ 1 / Real.sqrt 20 ≤ 0.224 :=
  inv_sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- All 12 items of `atkinsTwelveDimDemandRates` (including items `1` and `7` of the 2D
test problems) have strictly positive annual rates in `[20, 40]`, so their Poisson CVs lie in
`[0.158, 0.224]` (`tab:atkins12item_description`). -/
theorem atkinsTwelveDimDemandRates_pos_and_poisson_cv :
    ∀ i : Fin 12, 0 < atkinsTwelveDimDemandRates i ∧
      (0.158 : ℝ) ≤ 1 / Real.sqrt (atkinsTwelveDimDemandRates i) ∧
      1 / Real.sqrt (atkinsTwelveDimDemandRates i) ≤ 0.224 := by
  intro i
  have hbounds : (20 : ℝ) ≤ atkinsTwelveDimDemandRates i ∧
      atkinsTwelveDimDemandRates i ≤ 40 := by
    rw [atkinsTwelveDimDemandRates_def]
    fin_cases i <;> norm_num
  have hpos : 0 < atkinsTwelveDimDemandRates i := by linarith [hbounds.1]
  refine ⟨hpos, ?_, ?_⟩
  · have h40 := poisson_cv_bounds_40.1
    have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hbounds.2)
    linarith
  · have h20 := poisson_cv_bounds_20.2
    have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt hbounds.1)
    linarith

/-- All 50 items of `sjrpFiftyDimDemandRates` have strictly positive demand rates in
`[12.5, 50]` (`tab:100dtest`). -/
theorem sjrpFiftyDimDemandRates_pos :
    ∀ i : Fin 50, (12.5 : ℝ) ≤ sjrpFiftyDimDemandRates i ∧
      sjrpFiftyDimDemandRates i ≤ 50 ∧ 0 < sjrpFiftyDimDemandRates i := by
  intro i
  rw [sjrpFiftyDimDemandRates_def]
  simp only
  split_ifs <;> norm_num

/-- Negative binomial moment-matching characterization (`sec:testproblems_benchmarks`):
for `μ > 0` and `cv > 0`, a valid negative binomial distribution `negativeBinomialMeasure r p`
has mean `μ` and variance `(cv * μ)^2` iff `1 < cv^2 * μ` and
`r = μ / (cv^2 * μ - 1)`, `p = 1 / (cv^2 * μ)`. -/
theorem negBinParams_eq_iff {μ cv r p : ℝ} (hμ : 0 < μ) (hcv : 0 < cv)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ∂((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) = μ ∧
      Var[id; (negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)] = (cv * μ) ^ 2) ↔
      1 < cv ^ 2 * μ ∧ r = μ / (cv ^ 2 * μ - 1) ∧ p = 1 / (cv ^ 2 * μ) := by
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr hp hp1,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr hp hp1]
  constructor
  · rintro ⟨hmean, hvar⟩
    have hp_lt_one : p < 1 := lt_of_le_of_ne hp1 fun hpeq ↦ by
      rw [hpeq, sub_self, mul_zero, zero_div] at hmean
      linarith
    have hvar_eq : r * (1 - p) / p ^ 2 = (r * (1 - p) / p) / p := by ring
    rw [hvar_eq, hmean] at hvar
    have hcmu_pos : 0 < cv ^ 2 * μ := by positivity
    have hp_eq : p = 1 / (cv ^ 2 * μ) := by
      field_simp [hp.ne', hcmu_pos.ne'] at hvar ⊢
      nlinarith
    have hgt : 1 < cv ^ 2 * μ := by
      rw [hp_eq, one_div_lt hcmu_pos zero_lt_one] at hp_lt_one
      linarith
    have hr_eq : r = μ / (cv ^ 2 * μ - 1) := by
      rw [hp_eq] at hmean
      have hden : cv ^ 2 * μ - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hcmu_pos.ne', hden] at hmean ⊢
      nlinarith
    exact ⟨hgt, hr_eq, hp_eq⟩
  · rintro ⟨hgt, rfl, rfl⟩
    have hcmu_pos : 0 < cv ^ 2 * μ := by positivity
    have hden : cv ^ 2 * μ - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have h1p : (1 - 1 / (cv ^ 2 * μ)) / (1 / (cv ^ 2 * μ)) = cv ^ 2 * μ - 1 := by
      field_simp [hcmu_pos.ne']
    have hmean_eq : μ / (cv ^ 2 * μ - 1) * (1 - 1 / (cv ^ 2 * μ)) / (1 / (cv ^ 2 * μ)) = μ := by
      rw [mul_div_assoc, h1p, div_mul_cancel₀ _ hden]
    refine ⟨hmean_eq, ?_⟩
    have hsq : μ / (cv ^ 2 * μ - 1) * (1 - 1 / (cv ^ 2 * μ)) / (1 / (cv ^ 2 * μ)) ^ 2 =
        (μ / (cv ^ 2 * μ - 1) * (1 - 1 / (cv ^ 2 * μ)) / (1 / (cv ^ 2 * μ))) /
          (1 / (cv ^ 2 * μ)) := by ring
    rw [hsq, hmean_eq, one_div, div_inv_eq_mul]
    ring

/-- Existence and uniqueness of valid negative binomial parameters `(r, p)` with `0 < r` and
`0 < p < 1` matching any mean `μ > 0` and overdispersed coefficient of variation `cv > 0`
satisfying `1 < cv^2 * μ` (`sec:testproblems_benchmarks`). -/
theorem existsUnique_negBinParams_of_mean_cv {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv)
    (hgt : 1 < cv ^ 2 * μ) :
    ∃! rp : ℝ × ℝ, 0 < rp.1 ∧ 0 < rp.2 ∧ rp.2 < 1 ∧
      ∫ x : ℝ, x ∂((negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)) = μ ∧
      Var[id; (negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)] = (cv * μ) ^ 2 := by
  let r₀ : ℝ := μ / (cv ^ 2 * μ - 1)
  let p₀ : ℝ := 1 / (cv ^ 2 * μ)
  have hcmu_pos : 0 < cv ^ 2 * μ := by positivity
  have hr₀_pos : 0 < r₀ := div_pos hμ (sub_pos.mpr hgt)
  have hp₀_pos : 0 < p₀ := one_div_pos.mpr hcmu_pos
  have hp₀_lt : p₀ < 1 := (one_div_lt hcmu_pos zero_lt_one).mpr (by linarith)
  have hmatch := (negBinParams_eq_iff hμ hcv hr₀_pos.le hp₀_pos hp₀_lt.le).mpr ⟨hgt, rfl, rfl⟩
  refine ⟨(r₀, p₀), ⟨hr₀_pos, hp₀_pos, hp₀_lt, hmatch.1, hmatch.2⟩, ?_⟩
  rintro ⟨r, p⟩ ⟨hr, hp, hp1, hm, hv⟩
  have heq := (negBinParams_eq_iff hμ hcv hr.le hp hp1.le).mp ⟨hm, hv⟩
  exact Prod.ext heq.2.1 heq.2.2

/-- For every item of `atkinsTwelveDimDemandRates` and both `cv = 0.5` and `cv = 1.0`, there
exist unique negative binomial parameters `(r, p)` with `0 < r` and `0 < p < 1` matching the
item's mean demand rate and target CV (`sec:testproblems_benchmarks`). -/
theorem atkinsTwelveDim_negBin_existsUnique {cv : ℝ} (hcv : cv = 0.5 ∨ cv = 1) (i : Fin 12) :
    ∃! rp : ℝ × ℝ, 0 < rp.1 ∧ 0 < rp.2 ∧ rp.2 < 1 ∧
      ∫ x : ℝ, x ∂((negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)) =
        atkinsTwelveDimDemandRates i ∧
      Var[id; (negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)] =
        (cv * atkinsTwelveDimDemandRates i) ^ 2 := by
  have hrate := (atkinsTwelveDimDemandRates_pos_and_poisson_cv i).1
  have hge20 : (20 : ℝ) ≤ atkinsTwelveDimDemandRates i := by
    rw [atkinsTwelveDimDemandRates_def]
    fin_cases i <;> norm_num
  have hcv_pos : 0 < cv := by rcases hcv with rfl | rfl <;> norm_num
  have hcv_sq : (0.25 : ℝ) ≤ cv ^ 2 := by rcases hcv with rfl | rfl <;> norm_num
  exact existsUnique_negBinParams_of_mean_cv hrate hcv_pos (by nlinarith)

/-- For every item of `sjrpFiftyDimDemandRates` and both `cv = 0.5` and `cv = 1.0`, there exist
unique negative binomial parameters `(r, p)` with `0 < r` and `0 < p < 1` matching the item's
mean demand rate and target CV (`sec:testproblems_benchmarks`, `tab:100dtest`). -/
theorem sjrpFiftyDim_negBin_existsUnique {cv : ℝ} (hcv : cv = 0.5 ∨ cv = 1) (i : Fin 50) :
    ∃! rp : ℝ × ℝ, 0 < rp.1 ∧ 0 < rp.2 ∧ rp.2 < 1 ∧
      ∫ x : ℝ, x ∂((negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)) =
        sjrpFiftyDimDemandRates i ∧
      Var[id; (negativeBinomialMeasure rp.1 rp.2).map (Nat.cast : ℕ → ℝ)] =
        (cv * sjrpFiftyDimDemandRates i) ^ 2 := by
  have hrate := sjrpFiftyDimDemandRates_pos i
  have hcv_pos : 0 < cv := by rcases hcv with rfl | rfl <;> norm_num
  have hcv_sq : (0.25 : ℝ) ≤ cv ^ 2 := by rcases hcv with rfl | rfl <;> norm_num
  exact existsUnique_negBinParams_of_mean_cv hrate.2.2 hcv_pos (by nlinarith [hrate.1])

/-- Cost-parameter admissibility for the 12-dimensional test problems
(`tab:atkins12item_description`) whenever `0 ≤ c₀`, `0 ≤ p`, and `0 < r`. -/
theorem atkinsTwelveDimCosts_admissible {c₀ p r : ℝ} (hc₀ : 0 ≤ c₀) (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ (atkinsTwelveDimCosts c₀ p r).fixedCost ∧
      (∀ i : Fin 12, 0 < (atkinsTwelveDimCosts c₀ p r).varCost i) ∧
      (∀ i : Fin 12, 0 < (atkinsTwelveDimCosts c₀ p r).holdCost i) ∧
      (∀ i : Fin 12, 0 ≤ (atkinsTwelveDimCosts c₀ p r).penaltyCost i) ∧
      0 < (atkinsTwelveDimCosts c₀ p r).discount := by
  rw [atkinsTwelveDimCosts_def]
  refine ⟨hc₀, fun i ↦ by fin_cases i <;> norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by simpa using hp, hr⟩

/-- Cost-parameter admissibility for the 50-dimensional three-group test problems
(`tab:100dtest`) whenever `0 ≤ c₀` and `0 < r`. -/
theorem sjrpFiftyDimCosts_admissible {c₀ r : ℝ} (hc₀ : 0 ≤ c₀) (hr : 0 < r) :
    0 ≤ (sjrpFiftyDimCosts c₀ r).fixedCost ∧
      (∀ i : Fin 50, 0 < (sjrpFiftyDimCosts c₀ r).varCost i) ∧
      (∀ i : Fin 50, 0 < (sjrpFiftyDimCosts c₀ r).holdCost i) ∧
      (∀ i : Fin 50, 0 < (sjrpFiftyDimCosts c₀ r).penaltyCost i) ∧
      0 < (sjrpFiftyDimCosts c₀ r).discount := by
  rw [sjrpFiftyDimCosts_def]
  refine ⟨hc₀, ?_, ?_, ?_, hr⟩ <;> intro i <;> simp only <;> split_ifs <;> norm_num

end DemandDistributions

/-! ### Periodic Review `(R, S)` Proposition `prop:RS` (`app:C2`, `minor1.tex` lines 2959–3023) -/

section PeriodicReviewRS

private lemma ae_summable_of_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF_int : ∀ k, Integrable (F k) P)
    (hF_sum : Summable fun k ↦ ∫ ω, ‖F k ω‖ ∂P) :
    ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ ‖F k ω‖ := by
  have hlin : ∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P ≠ ∞ := by
    simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hlt : ∫⁻ ω, ∑' k : ℕ, ‖F k ω‖ₑ ∂P < ∞ := by
    rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
    exact lt_top_iff_ne_top.mpr hlin
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF_int k).1.eNorm) hlt.ne] with ω hω
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne

private lemma integrable_tsum_of_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF_int : ∀ k, Integrable (F k) P)
    (hF_sum : Summable fun k ↦ ∫ ω, ‖F k ω‖ ∂P) :
    Integrable (fun ω ↦ ∑' k : ℕ, F k ω) P := by
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, F k ω) atTop (𝓝 (∑' k : ℕ, F k ω)) :=
    (ae_summable_of_summable_integral_norm hF_int hF_sum).mono fun _ h ↦
      h.of_norm.hasSum.tendsto_sum_nat
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' k : ℕ, F k ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ (hF_int k).1) hae_lim
  have hlin : ∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P < ∞ := by
    simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  rw [← lintegral_tsum fun k ↦ (hF_int k).1.eNorm] at hlin
  exact ⟨hmeas, lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlin⟩

private lemma hasSum_pow_mul_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hfun : (fun k : ℕ ↦ r ^ (k + 1)) = fun k : ℕ ↦ r * r ^ k := funext fun k ↦ pow_succ' r k
  rw [hfun, hsum.tsum_eq, div_eq_mul_inv]

private lemma sjrpItemStateCost_eq_max (hᵢ pᵢ u : ℝ) :
    sjrpItemStateCost hᵢ pᵢ u = hᵢ * max u 0 + pᵢ * max (-u) 0 := by
  by_cases hu : 0 ≤ u
  · rw [sjrpItemStateCost_of_nonneg hu, max_eq_left hu, max_eq_right (by linarith)]
    ring
  · have hlt : u < 0 := not_le.mp hu
    rw [sjrpItemStateCost_of_neg hlt, max_eq_right hlt.le, max_eq_left (by linarith)]
    ring

private lemma integrable_sjrpItemStateCost_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hᵢ pᵢ Sᵢ : ℝ} {D : Ω → ℝ}
    (hD : Integrable D P) :
    Integrable (fun ω ↦ sjrpItemStateCost hᵢ pᵢ (Sᵢ - D ω)) P := by
  simp_rw [sjrpItemStateCost_eq_max]
  have hd : Integrable (fun ω ↦ Sᵢ - D ω) P := (integrable_const Sᵢ).sub hD
  exact ((hd.sup (integrable_const 0)).const_mul hᵢ).add
    (((hd.neg).sup (integrable_const 0)).const_mul pᵢ)

private lemma continuous_sjrpItemStateCost_sub (hᵢ pᵢ Sᵢ : ℝ) :
    Continuous fun u : ℝ ↦ sjrpItemStateCost hᵢ pᵢ (Sᵢ - u) := by
  simp_rw [sjrpItemStateCost_eq_max]
  fun_prop

private lemma summable_gamma_pow_mul {R : ℕ} (hR : 1 ≤ R) {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable fun k : ℕ ↦ γ ^ ((k + 1) * R) * c := by
  have hpow : (fun k : ℕ ↦ γ ^ ((k + 1) * R) * c) = fun k : ℕ ↦ c * γ ^ R * (γ ^ R) ^ k := by
    ext k
    rw [mul_comm (k + 1) R, pow_mul, pow_succ']
    ring
  rw [hpow]
  exact ((hasSum_geometric_of_lt_one (pow_nonneg hγ0 R)
    (pow_lt_one₀ hγ0 hγ1 (by omega))).summable).mul_left _

private lemma rsFixedTerm_int_and_sum {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hR : 1 ≤ R) (c₀ γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D_cycle : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hId : ∀ k : ℕ, IdentDistrib (D_cycle k) (D_cycle 0) P P) :
    (∀ k : ℕ, Integrable (fun ω ↦ γ ^ ((k + 1) * R) *
      (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)) P) ∧
      Summable fun k : ℕ ↦ ∫ ω, ‖γ ^ ((k + 1) * R) *
        (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)‖ ∂P := by
  let Sset : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < ∑ i : Fin d, x i}
  have hS_meas : MeasurableSet Sset :=
    measurableSet_lt measurable_const (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, x i).measurable
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := Sset.indicator fun _ ↦ c₀
  have hφ_meas : Measurable φ := measurable_const.indicator hS_meas
  have hbound : ∀ k ω, ‖γ ^ ((k + 1) * R) *
      (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)‖ ≤ γ ^ ((k + 1) * R) * |c₀| := by
    intro k ω
    have hpow_nn : 0 ≤ γ ^ ((k + 1) * R) := pow_nonneg hγ0 _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
    refine mul_le_mul_of_nonneg_left ?_ hpow_nn
    split_ifs <;> simp
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ γ ^ ((k + 1) * R) *
      (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)) P := by
    intro k
    refine Integrable.of_bound
      ((((hφ_meas.comp_aemeasurable (hId k).aemeasurable_fst).aestronglyMeasurable).const_mul
          (γ ^ ((k + 1) * R))).congr
        (Eventually.of_forall fun ω ↦ by
          by_cases h : 0 < ∑ i : Fin d, D_cycle k ω i <;>
            simp [Function.comp_apply, φ, Sset, h]))
      (γ ^ ((k + 1) * R) * |c₀|) (Eventually.of_forall (hbound k))
  refine ⟨hint, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (summable_gamma_pow_mul hR hγ0 hγ1 (c := |c₀|))⟩
  calc
    ∫ ω, ‖γ ^ ((k + 1) * R) * (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)‖ ∂P
        ≤ ∫ _ω : Ω, γ ^ ((k + 1) * R) * |c₀| ∂P :=
      integral_mono (hint k).norm (integrable_const _) (hbound k)
    _ = γ ^ ((k + 1) * R) * |c₀| := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Periodic review `(R, S)` expected total discounted fixed ordering cost when `S = 0`
(`prop:RS`(a), `eq:RS_ordering0`): no setup cost is incurred at time `0`, and at times
`(k + 1) * R` a setup cost `c₀` is incurred whenever total cycle demand `∑ i, D_cycle k ω i` is
strictly positive. -/
theorem prop_RS_fixedCost_zero {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 1 ≤ R) {c₀ γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D_cycle : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hId : ∀ k : ℕ, IdentDistrib (D_cycle k) (D_cycle 0) P P) :
    ∫ ω, (∑' k : ℕ, γ ^ ((k + 1) * R) *
        (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)) ∂P =
      rsFixedCostZero c₀ γ R (P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i}) := by
  let Sset : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < ∑ i : Fin d, x i}
  have hS_meas : MeasurableSet Sset :=
    measurableSet_lt measurable_const (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, x i).measurable
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := Sset.indicator fun _ ↦ c₀
  have hφ_meas : Measurable φ := measurable_const.indicator hS_meas
  obtain ⟨hF_int, hF_sum⟩ := rsFixedTerm_int_and_sum hR c₀ γ hγ0 hγ1 D_cycle hId
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_eq : ∀ k : ℕ,
      ∫ ω, γ ^ ((k + 1) * R) * (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0) ∂P =
        (γ ^ R) ^ (k + 1) * (c₀ * P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i}) := by
    intro k
    have hite : ∀ ω, (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0) =
        φ (D_cycle k ω) := fun ω ↦ by
      by_cases h : 0 < ∑ i : Fin d, D_cycle k ω i <;> simp [φ, Sset, h]
    have hid_φ : IdentDistrib (fun ω ↦ φ (D_cycle k ω)) (fun ω ↦ φ (D_cycle 0 ω)) P P :=
      (hId k).comp hφ_meas
    have hmap_int : ∫ ω, φ (D_cycle 0 ω) ∂P =
        c₀ * P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i} := by
      have hae0 := (hId 0).aemeasurable_fst
      have hpre : (D_cycle 0) ⁻¹' Sset = {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i} := rfl
      rw [← integral_map hae0 hφ_meas.aestronglyMeasurable]
      simp only [φ, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        measureReal_def, Measure.map_apply_of_aemeasurable hae0 hS_meas, hpre]
      ring
    simp_rw [hite, integral_const_mul, hid_φ.integral_eq, hmap_int, mul_comm (k + 1) R, pow_mul]
  simp_rw [hterm_eq, tsum_mul_right,
    hasSum_pow_mul_shift (pow_nonneg hγ0 R) (pow_lt_one₀ hγ0 hγ1 (by omega)), rsFixedCostZero_def]
  ring

/-- Periodic review `(R, S)` expected total discounted fixed ordering cost when `S ∈ ℝ₊^d`
satisfies `∃ i, 0 < S i` (`prop:RS`(a), `eq:RS_ordering1`): an initial order is placed at time
`0`, adding `c₀` to `rsFixedCostZero`. -/
theorem prop_RS_fixedCost_pos {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 1 ≤ R) {c₀ γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {S : EuclideanSpace ℝ (Fin d)}
    (hS_nn : S ∈ nonnegOrderSet d) (hS_pos : ∃ i : Fin d, 0 < S i)
    (D_cycle : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hId : ∀ k : ℕ, IdentDistrib (D_cycle k) (D_cycle 0) P P) :
    (if 0 < ∑ i : Fin d, S i then c₀ else 0) +
      ∫ ω, (∑' k : ℕ, γ ^ ((k + 1) * R) *
        (if 0 < ∑ i : Fin d, D_cycle k ω i then c₀ else 0)) ∂P =
      rsFixedCostPos c₀ γ R (P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i}) := by
  rw [mem_nonnegOrderSet] at hS_nn
  obtain ⟨i₀, hi₀⟩ := hS_pos
  have hsum_pos : 0 < ∑ i : Fin d, S i :=
    Finset.sum_pos' (fun i _ ↦ hS_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  rw [ite_eq_left hsum_pos, prop_RS_fixedCost_zero P hR hγ0 hγ1 D_cycle hId,
    rsFixedCostZero_def, rsFixedCostPos_def]

private lemma rsVarTerm_int_and_sum {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hR : 1 ≤ R) (cᵢ γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (D_cycle : ℕ → Ω → ℝ) (hId : ∀ k : ℕ, IdentDistrib (D_cycle k) (D_cycle 0) P P)
    (hInt : Integrable (D_cycle 0) P) :
    (∀ k : ℕ, Integrable (fun ω ↦ γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)) P) ∧
      Summable fun k : ℕ ↦ ∫ ω, ‖γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)‖ ∂P := by
  refine ⟨fun k ↦ (((hId k).symm.integrable_snd hInt).const_mul cᵢ).const_mul _, ?_⟩
  have hterm : (fun k : ℕ ↦ ∫ ω, ‖γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)‖ ∂P) =
      fun k : ℕ ↦ γ ^ ((k + 1) * R) * (|cᵢ| * ∫ ω, |D_cycle 0 ω| ∂P) := by
    ext k
    have hid_norm : IdentDistrib (fun ω ↦ |D_cycle k ω|) (fun ω ↦ |D_cycle 0 ω|) P P :=
      (hId k).comp continuous_abs.measurable
    have hrew : (fun ω ↦ ‖γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)‖) =
        fun ω ↦ γ ^ ((k + 1) * R) * (|cᵢ| * |D_cycle k ω|) := by
      ext ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    rw [hrew, integral_const_mul, integral_const_mul, hid_norm.integral_eq]
  rw [hterm]
  exact summable_gamma_pow_mul hR hγ0 hγ1

/-- Expected total discounted variable ordering cost for item `i` under `(R, S)` (`prop:RS`(b),
`minor1.tex` lines 2959–3023, proof lines 3005–3012):
`cᵢ Sᵢ + (γ^R / (1 - γ^R)) * cᵢ * E[Dᵢ^{(R)}]`. -/
theorem rsDiscountedVarCost_eq {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hR : 1 ≤ R) (cᵢ Sᵢ γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (D_cycle : ℕ → Ω → ℝ) (hId : ∀ k : ℕ, IdentDistrib (D_cycle k) (D_cycle 0) P P)
    (hInt : Integrable (D_cycle 0) P) :
    cᵢ * Sᵢ + ∫ ω, (∑' k : ℕ, γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)) ∂P =
      cᵢ * Sᵢ + (γ ^ R / (1 - γ ^ R)) * (cᵢ * ∫ ω, D_cycle 0 ω ∂P) := by
  obtain ⟨hF_int, hF_sum⟩ := rsVarTerm_int_and_sum hR cᵢ γ hγ0 hγ1 D_cycle hId hInt
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k : ℕ,
      ∫ ω, γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω) ∂P =
        (γ ^ R) ^ (k + 1) * (cᵢ * ∫ ω, D_cycle 0 ω ∂P) := fun k ↦ by
    rw [integral_const_mul, integral_const_mul, (hId k).integral_eq, mul_comm (k + 1) R, pow_mul]
  simp_rw [hterm, tsum_mul_right,
    hasSum_pow_mul_shift (pow_nonneg hγ0 R) (pow_lt_one₀ hγ0 hγ1 (by omega))]

private lemma rsStateTerm_int_and_sum {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hR : 1 ≤ R) (hᵢ pᵢ Sᵢ γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D_within : ℕ → Fin R → Ω → ℝ)
    (hId : ∀ k (r : Fin R), IdentDistrib (D_within k r) (D_within 0 r) P P)
    (hInt : ∀ r : Fin R, Integrable (D_within 0 r) P) :
    (∀ k : ℕ, Integrable (fun ω ↦ ∑ r : Fin R,
      γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)) P) ∧
      Summable fun k : ℕ ↦ ∫ ω, ‖∑ r : Fin R,
        γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)‖ ∂P := by
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ ∑ r : Fin R,
      γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)) P := fun k ↦
    integrable_finsetSum _ fun r _ ↦
      (integrable_sjrpItemStateCost_sub ((hId k r).symm.integrable_snd (hInt r))).const_mul _
  let M : ℝ := ∑ r : Fin R, γ ^ (r : ℕ) *
    ∫ ω, |sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω)| ∂P
  have hM_sum : Summable fun k : ℕ ↦ (γ ^ R) ^ k * M :=
    ((hasSum_geometric_of_lt_one (pow_nonneg hγ0 R)
      (pow_lt_one₀ hγ0 hγ1 (by omega))).summable).mul_right M
  refine ⟨hint, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hM_sum⟩
  have hint_abs : ∀ r : Fin R, Integrable (fun ω ↦ (γ ^ R) ^ k *
      (γ ^ (r : ℕ) * |sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)|)) P := fun r ↦
    (((integrable_sjrpItemStateCost_sub ((hId k r).symm.integrable_snd (hInt r))).abs).const_mul
      _).const_mul _
  have hpt : ∀ ω, ‖∑ r : Fin R, γ ^ (k * R + (r : ℕ)) *
        sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)‖ ≤
      ∑ r : Fin R, (γ ^ R) ^ k *
        (γ ^ (r : ℕ) * |sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)|) := fun ω ↦ by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _),
      pow_add, mul_comm k R, pow_mul, mul_assoc]
  refine (integral_mono (hint k).norm (integrable_finsetSum _ fun r _ ↦ hint_abs r) hpt).trans_eq
    ?_
  rw [integral_finsetSum _ fun r _ ↦ hint_abs r]
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hid_abs : IdentDistrib (fun ω ↦ |sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)|)
      (fun ω ↦ |sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω)|) P P :=
    (hId k r).comp (continuous_abs.comp (continuous_sjrpItemStateCost_sub hᵢ pᵢ Sᵢ)).measurable
  rw [hid_abs.integral_eq]

/-- Expected total discounted holding and backlogging cost for item `i` under `(R, S)`
(`prop:RS`(b), `minor1.tex` lines 2959–3023, proof lines 3013–3020):
`(1 / (1 - γ^R)) * ∑ r : Fin R, γ^r * E[fᵢ(Sᵢ - Dᵢ^{(r+1)})]`. -/
theorem rsDiscountedStateCost_eq {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 1 ≤ R) (hᵢ pᵢ Sᵢ γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D_within : ℕ → Fin R → Ω → ℝ)
    (hId : ∀ k (r : Fin R), IdentDistrib (D_within k r) (D_within 0 r) P P)
    (hInt : ∀ r : Fin R, Integrable (D_within 0 r) P) :
    ∫ ω, (∑' k : ℕ, ∑ r : Fin R,
        γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)) ∂P =
      (1 / (1 - γ ^ R)) * ∑ r : Fin R, γ ^ (r : ℕ) *
        ∫ ω, sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω) ∂P := by
  obtain ⟨hF_int, hF_sum⟩ := rsStateTerm_int_and_sum hR hᵢ pᵢ Sᵢ γ hγ0 hγ1 D_within hId hInt
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k : ℕ,
      ∫ ω, (∑ r : Fin R,
          γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω)) ∂P =
        (γ ^ R) ^ k * ∑ r : Fin R, γ ^ (r : ℕ) *
          ∫ ω, sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω) ∂P := fun k ↦ by
    rw [integral_finsetSum _ fun r _ ↦
      (integrable_sjrpItemStateCost_sub ((hId k r).symm.integrable_snd (hInt r))).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hid_cost : IdentDistrib (fun ω ↦ sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω))
        (fun ω ↦ sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω)) P P :=
      (hId k r).comp (continuous_sjrpItemStateCost_sub hᵢ pᵢ Sᵢ).measurable
    rw [integral_const_mul, hid_cost.integral_eq, pow_add, mul_comm k R, pow_mul, mul_assoc]
  simp_rw [hterm, tsum_mul_right,
    tsum_geometric_of_lt_one (pow_nonneg hγ0 R) (pow_lt_one₀ hγ0 hγ1 (by omega)), one_div]

/-- Proposition `prop:RS`(b) (`eq:RS_inv`, `minor1.tex` lines 2959–3023, eq. line 2978): expected
total discounted holding, backlogging, and variable ordering cost for item `i` equals
`rsItemCost cᵢ Sᵢ γ R expStateCost expDemandR`. -/
theorem prop_RS_itemCost {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 1 ≤ R) {cᵢ hᵢ pᵢ Sᵢ γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D_within : ℕ → Fin R → Ω → ℝ)
    (D_cycle : ℕ → Ω → ℝ)
    (hId_within : ∀ k (r : Fin R), IdentDistrib (D_within k r) (D_within 0 r) P P)
    (hId_cycle : ∀ k, IdentDistrib (D_cycle k) (D_cycle 0) P P)
    (hInt_within : ∀ r : Fin R, Integrable (D_within 0 r) P)
    (hInt_cycle : Integrable (D_cycle 0) P) :
    cᵢ * Sᵢ + ∫ ω, ((∑' k : ℕ, γ ^ ((k + 1) * R) * (cᵢ * D_cycle k ω)) +
        (∑' k : ℕ, ∑ r : Fin R,
          γ ^ (k * R + (r : ℕ)) * sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within k r ω))) ∂P =
      rsItemCost cᵢ Sᵢ γ R
        (fun r ↦ ∫ ω, sjrpItemStateCost hᵢ pᵢ (Sᵢ - D_within 0 r ω) ∂P)
        (∫ ω, D_cycle 0 ω ∂P) := by
  obtain ⟨hv_int, hv_sum⟩ := rsVarTerm_int_and_sum hR cᵢ γ hγ0 hγ1 D_cycle hId_cycle hInt_cycle
  obtain ⟨hs_int, hs_sum⟩ := rsStateTerm_int_and_sum hR hᵢ pᵢ Sᵢ γ hγ0 hγ1 D_within hId_within
    hInt_within
  have hvar := rsDiscountedVarCost_eq P hR cᵢ Sᵢ γ hγ0 hγ1 D_cycle hId_cycle hInt_cycle
  have hst := rsDiscountedStateCost_eq P hR hᵢ pᵢ Sᵢ γ hγ0 hγ1 D_within hId_within hInt_within
  rw [integral_add (integrable_tsum_of_summable_integral_norm hv_int hv_sum)
      (integrable_tsum_of_summable_integral_norm hs_int hs_sum),
    rsItemCost_def]
  linarith

/-- Total expected discounted cost of an `(R, S)` policy over all `d` items (`prop:RS`(a)-(b),
`minor1.tex` lines 2959–3023), decomposing `sjrpOrderCost` and `sjrpStateCost` across nonnegative
cycle demands into the fixed setup cost (`rsFixedCostZero` when `S = 0` or `rsFixedCostPos` when
`∃ i, 0 < S i`) plus `∑ i, rsItemCost ...`. -/
theorem prop_RS_totalCost_eq {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d) (hR : 1 ≤ R)
    (hγ0 : 0 ≤ C.discount) (hγ1 : C.discount < 1) {S : EuclideanSpace ℝ (Fin d)}
    (hS_nn : S ∈ nonnegOrderSet d) (D_within : ℕ → Fin R → Ω → EuclideanSpace ℝ (Fin d))
    (D_cycle : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hD_nn : ∀ k ω, D_cycle k ω ∈ nonnegOrderSet d)
    (hId_within : ∀ k (r : Fin R) (i : Fin d),
      IdentDistrib (fun ω ↦ D_within k r ω i) (fun ω ↦ D_within 0 r ω i) P P)
    (hId_cycle : ∀ k, IdentDistrib (D_cycle k) (D_cycle 0) P P)
    (hInt_within : ∀ (r : Fin R) (i : Fin d), Integrable (fun ω ↦ D_within 0 r ω i) P)
    (hInt_cycle : ∀ i : Fin d, Integrable (fun ω ↦ D_cycle 0 ω i) P) :
    sjrpOrderCost C S +
      ∫ ω, ((∑' k : ℕ, C.discount ^ ((k + 1) * R) * sjrpOrderCost C (D_cycle k ω)) +
          (∑' k : ℕ, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
            sjrpStateCost C (S - D_within k r ω))) ∂P =
      (if 0 < ∑ i : Fin d, S i then
          rsFixedCostPos C.fixedCost C.discount R (P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i})
        else
          rsFixedCostZero C.fixedCost C.discount R
            (P.real {ω | 0 < ∑ i : Fin d, D_cycle 0 ω i})) +
        ∑ i : Fin d, rsItemCost (C.varCost i) (S i) C.discount R
          (fun r ↦ ∫ ω, sjrpItemStateCost (C.holdCost i) (C.penaltyCost i)
            (S i - D_within 0 r ω i) ∂P)
          (∫ ω, D_cycle 0 ω i ∂P) := by
  have hord_dec : ∀ y ∈ nonnegOrderSet d,
      sjrpOrderCost C y = (if 0 < ∑ i : Fin d, y i then C.fixedCost else 0) +
        ∑ i : Fin d, C.varCost i * y i := by
    intro y hy
    rw [mem_nonnegOrderSet] at hy
    rw [sjrpOrderCost_def]
    split_ifs with hsum
    · rfl
    · have hy0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), y i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hy i).mp
          (le_antisymm (not_lt.mp hsum) (Finset.sum_nonneg fun i _ ↦ hy i))
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hy0 i hi, mul_zero], add_zero]
  have hId_coord : ∀ (k : ℕ) (i : Fin d),
      IdentDistrib (fun ω ↦ D_cycle k ω i) (fun ω ↦ D_cycle 0 ω i) P P := fun k i ↦
    (hId_cycle k).comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i).measurable
  have hfix := rsFixedTerm_int_and_sum hR C.fixedCost C.discount hγ0 hγ1 D_cycle hId_cycle
  have hvar := fun i : Fin d ↦ rsVarTerm_int_and_sum hR (C.varCost i) C.discount hγ0 hγ1
    (fun k ω ↦ D_cycle k ω i) (fun k ↦ hId_coord k i) (hInt_cycle i)
  have hst := fun i : Fin d ↦ rsStateTerm_int_and_sum hR (C.holdCost i) (C.penaltyCost i) (S i)
    C.discount hγ0 hγ1 (fun k r ω ↦ D_within k r ω i) (fun k r ↦ hId_within k r i)
    (fun r ↦ hInt_within r i)
  have hint_item : ∀ i : Fin d, Integrable (fun ω ↦
      (∑' k : ℕ, C.discount ^ ((k + 1) * R) * (C.varCost i * D_cycle k ω i)) +
        (∑' k : ℕ, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
          sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (S i - D_within k r ω i))) P :=
    fun i ↦ (integrable_tsum_of_summable_integral_norm (hvar i).1 (hvar i).2).add
      (integrable_tsum_of_summable_integral_norm (hst i).1 (hst i).2)
  have hvar_ae : ∀ᵐ ω ∂P, ∀ i : Fin d, Summable fun k : ℕ ↦
      C.discount ^ ((k + 1) * R) * (C.varCost i * D_cycle k ω i) :=
    ae_all_iff.mpr fun i ↦
      (ae_summable_of_summable_integral_norm (hvar i).1 (hvar i).2).mono fun _ h ↦ h.of_norm
  have hst_ae : ∀ᵐ ω ∂P, ∀ i : Fin d, Summable fun k : ℕ ↦ ∑ r : Fin R,
      C.discount ^ (k * R + (r : ℕ)) *
        sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (S i - D_within k r ω i) :=
    ae_all_iff.mpr fun i ↦
      (ae_summable_of_summable_integral_norm (hst i).1 (hst i).2).mono fun _ h ↦ h.of_norm
  have hfix_sum : ∀ ω : Ω, Summable fun k : ℕ ↦ C.discount ^ ((k + 1) * R) *
      (if 0 < ∑ i : Fin d, D_cycle k ω i then C.fixedCost else 0) := fun ω ↦ by
    refine Summable.of_norm_bounded (summable_gamma_pow_mul hR hγ0 hγ1 (c := |C.fixedCost|))
      fun k ↦ ?_
    have hpow_nn : 0 ≤ C.discount ^ ((k + 1) * R) := pow_nonneg hγ0 _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
    refine mul_le_mul_of_nonneg_left ?_ hpow_nn
    split_ifs <;> simp
  have hrew : (fun ω ↦ (∑' k : ℕ, C.discount ^ ((k + 1) * R) * sjrpOrderCost C (D_cycle k ω)) +
        (∑' k : ℕ, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
          sjrpStateCost C (S - D_within k r ω))) =ᵐ[P]
      fun ω ↦ (∑' k : ℕ, C.discount ^ ((k + 1) * R) *
          (if 0 < ∑ i : Fin d, D_cycle k ω i then C.fixedCost else 0)) +
        ∑ i : Fin d, ((∑' k : ℕ, C.discount ^ ((k + 1) * R) * (C.varCost i * D_cycle k ω i)) +
          (∑' k : ℕ, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
            sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (S i - D_within k r ω i))) := by
    filter_upwards [hvar_ae, hst_ae] with ω hvar_ω hst_ω
    have hord_k : (fun k : ℕ ↦ C.discount ^ ((k + 1) * R) * sjrpOrderCost C (D_cycle k ω)) =
        fun k : ℕ ↦ C.discount ^ ((k + 1) * R) *
            (if 0 < ∑ i : Fin d, D_cycle k ω i then C.fixedCost else 0) +
          ∑ i : Fin d, C.discount ^ ((k + 1) * R) * (C.varCost i * D_cycle k ω i) :=
      funext fun k ↦ by rw [hord_dec (D_cycle k ω) (hD_nn k ω), mul_add, Finset.mul_sum]
    have hst_k : (fun k : ℕ ↦ ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
          sjrpStateCost C (S - D_within k r ω)) =
        fun k : ℕ ↦ ∑ i : Fin d, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
          sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (S i - D_within k r ω i) := by
      ext k
      simp_rw [sjrpStateCost_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [PiLp.sub_apply]
    rw [hord_k, hst_k, (hfix_sum ω).tsum_add (summable_sum fun i _ ↦ hvar_ω i),
      Summable.tsum_finsetSum (fun i _ ↦ hvar_ω i),
      Summable.tsum_finsetSum (fun i _ ↦ hst_ω i), add_assoc, ← Finset.sum_add_distrib]
  have hfix_int := integrable_tsum_of_summable_integral_norm hfix.1 hfix.2
  rw [integral_congr_ae hrew, integral_add hfix_int (integrable_finsetSum _ fun i _ ↦ hint_item i),
    integral_finsetSum Finset.univ fun i _ ↦ hint_item i]
  have hitems : ∑ i : Fin d, (C.varCost i * S i +
      ∫ ω, ((∑' k : ℕ, C.discount ^ ((k + 1) * R) * (C.varCost i * D_cycle k ω i)) +
        (∑' k : ℕ, ∑ r : Fin R, C.discount ^ (k * R + (r : ℕ)) *
          sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (S i - D_within k r ω i))) ∂P) =
      ∑ i : Fin d, rsItemCost (C.varCost i) (S i) C.discount R
        (fun r ↦ ∫ ω, sjrpItemStateCost (C.holdCost i) (C.penaltyCost i)
          (S i - D_within 0 r ω i) ∂P)
        (∫ ω, D_cycle 0 ω i ∂P) :=
    Finset.sum_congr rfl fun i _ ↦ prop_RS_itemCost P hR hγ0 hγ1
      (fun k r ω ↦ D_within k r ω i) (fun k ω ↦ D_cycle k ω i) (fun k r ↦ hId_within k r i)
      (fun k ↦ hId_coord k i) (fun r ↦ hInt_within r i) (hInt_cycle i)
  rw [Finset.sum_add_distrib] at hitems
  rw [hord_dec S hS_nn, prop_RS_fixedCost_zero P hR hγ0 hγ1 D_cycle hId_cycle]
  split_ifs with hsum
  · rw [rsFixedCostPos_def, rsFixedCostZero_def]; linarith
  · rw [rsFixedCostZero_def]; linarith

private lemma atkinsTwoDimBaseCosts_item0 :
    atkinsTwoDimBaseCosts.varCost 0 = 0.1 ∧
      atkinsTwoDimBaseCosts.holdCost 0 = 2 ∧
      atkinsTwoDimBaseCosts.penaltyCost 0 = 50 := by
  rw [atkinsTwoDimBaseCosts_def]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact affine relation between the `(R, S)` item cost `rsItemCost` and the base-stock
optimization objective `rsOptimalBaseStockObj` (`eq:optimalbasestock`, `minor1.tex` line 3034). -/
theorem rsItemCost_eq_optimalBaseStockObj {cᵢ γ : ℝ} {R : ℕ} (hγR : γ ^ R ≠ 1)
    (expStateCostAt : ℝ → Fin R → ℝ) (expDemandR y : ℝ) :
    rsItemCost cᵢ y γ R (expStateCostAt y) expDemandR =
      (1 / (1 - γ ^ R)) *
        (rsOptimalBaseStockObj cᵢ γ R expStateCostAt y + γ ^ R * (cᵢ * expDemandR)) := by
  rw [rsItemCost_def, rsOptimalBaseStockObj_def]
  have hden : 1 - γ ^ R ≠ 0 := sub_ne_zero.mpr hγR.symm
  field_simp [hden]

/-- Equivalence between minimizing the `(R, S)` item cost `rsItemCost` over `y ≥ 0` and
minimizing `rsOptimalBaseStockObj` over `y ≥ 0` (`eq:optimalbasestock`, `minor1.tex` line 3034). -/
theorem rsOptimalBaseStockObj_isMinOn_iff {cᵢ γ : ℝ} {R : ℕ} (hR : 1 ≤ R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (expStateCostAt : ℝ → Fin R → ℝ) (expDemandR yStar : ℝ) :
    IsMinOn (fun y ↦ rsItemCost cᵢ y γ R (expStateCostAt y) expDemandR) (Ici 0) yStar ↔
      IsMinOn (rsOptimalBaseStockObj cᵢ γ R expStateCostAt) (Ici 0) yStar := by
  have hγR_lt : γ ^ R < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  have hpos : 0 < 1 / (1 - γ ^ R) := one_div_pos.mpr (sub_pos.mpr hγR_lt)
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun y _ ↦ ?_
  rw [rsItemCost_eq_optimalBaseStockObj hγR_lt.ne expStateCostAt expDemandR yStar,
    rsItemCost_eq_optimalBaseStockObj hγR_lt.ne expStateCostAt expDemandR y,
    mul_le_mul_iff_right₀ hpos, add_le_add_iff_right]

/-- Non-vacuous concrete base-stock optimization witness (`eq:optimalbasestock`, `minor1.tex`
line 3034): on item `0` of `atkinsTwoDimBaseCosts` (`c₁ = 0.1`, `h₁ = 2`, `p₁ = 50`) with `R = 1`,
`γ = 1 / 2`, and unit demand, `yStar = 1 ∈ Ici 0` minimizes both `rsOptimalBaseStockObj` and
`rsItemCost`. -/
theorem atkinsTwoDim_rsOptimalBaseStock_witness :
    let c₁ : ℝ := atkinsTwoDimBaseCosts.varCost 0
    let h₁ : ℝ := atkinsTwoDimBaseCosts.holdCost 0
    let p₁ : ℝ := atkinsTwoDimBaseCosts.penaltyCost 0
    let expStateCostAt : ℝ → Fin 1 → ℝ := fun y _ ↦ sjrpItemStateCost h₁ p₁ (y - 1)
    (1 : ℝ) ∈ Ici (0 : ℝ) ∧
      IsMinOn (rsOptimalBaseStockObj c₁ (1 / 2) 1 expStateCostAt) (Ici 0) 1 ∧
      IsMinOn (fun y ↦ rsItemCost c₁ y (1 / 2) 1 (expStateCostAt y) 1) (Ici 0) 1 := by
  dsimp only
  obtain ⟨hc₁, hh₁, hp₁⟩ := atkinsTwoDimBaseCosts_item0
  have hmin : IsMinOn (rsOptimalBaseStockObj (atkinsTwoDimBaseCosts.varCost 0) (1 / 2) 1
      (fun y _ ↦ sjrpItemStateCost (atkinsTwoDimBaseCosts.holdCost 0)
        (atkinsTwoDimBaseCosts.penaltyCost 0) (y - 1))) (Ici 0) 1 := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
    intro y _
    rw [rsOptimalBaseStockObj_def, rsOptimalBaseStockObj_def, Fin.sum_univ_one, Fin.sum_univ_one,
      hc₁, hh₁, hp₁]
    simp only [Fin.val_zero, pow_zero, one_mul, sub_self, sjrpItemStateCost_zero, mul_zero,
      add_zero]
    by_cases hy : 0 ≤ y - 1
    · rw [sjrpItemStateCost_of_nonneg hy]; linarith
    · rw [sjrpItemStateCost_of_neg (not_le.mp hy)]; linarith
  refine ⟨by norm_num, hmin, ?_⟩
  exact (rsOptimalBaseStockObj_isMinOn_iff (R := 1) le_rfl (by norm_num) (by norm_num)
    _ 1 1).mpr hmin

end PeriodicReviewRS

/-! ### Can-Order Bounds and Performance Comparisons (`sec:computational_results`, `app:C2`) -/

section CanOrderAndComparisons

/-- Whenever `ω ∈ [0, 1]` and `sᵢ ≤ Sᵢ`, the can-order level `oᵢ = ω sᵢ + (1 - ω) Sᵢ` lies in
`[sᵢ, Sᵢ]` (`app:C2`, `minor1.tex` lines 3288, 3312). -/
theorem canOrderLevel_mem_Icc {ω sᵢ Sᵢ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hsS : sᵢ ≤ Sᵢ) :
    sᵢ ≤ canOrderLevel ω sᵢ Sᵢ ∧ canOrderLevel ω sᵢ Sᵢ ≤ Sᵢ := by
  rw [canOrderLevel_apply]
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- At `ω = 0`, the can-order level equals the order-up-to level `Sᵢ`
(`app:C2`, `minor1.tex` line 3312). -/
theorem canOrderLevel_zero (sᵢ Sᵢ : ℝ) : canOrderLevel 0 sᵢ Sᵢ = Sᵢ := by
  rw [canOrderLevel_apply]; ring

/-- At `ω = 1`, the can-order level equals the reorder point `sᵢ`
(`app:C2`, `minor1.tex` line 3312). -/
theorem canOrderLevel_one (sᵢ Sᵢ : ℝ) : canOrderLevel 1 sᵢ Sᵢ = sᵢ := by
  rw [canOrderLevel_apply]; ring

/-- When `sᵢ ≤ Sᵢ`, the can-order level `canOrderLevel ω sᵢ Sᵢ` is antitone in `ω`
(`app:C2`, `minor1.tex` line 3312). -/
theorem canOrderLevel_antitone {ω₁ ω₂ sᵢ Sᵢ : ℝ} (hsS : sᵢ ≤ Sᵢ) (hω : ω₁ ≤ ω₂) :
    canOrderLevel ω₂ sᵢ Sᵢ ≤ canOrderLevel ω₁ sᵢ Sᵢ := by
  rw [canOrderLevel_apply, canOrderLevel_apply]
  nlinarith

/-- Equivalent two-sided interval characterization of `sjrpPolicyMatches` for `0 < costNN`
(`sec:computational_results`, `minor1.tex` line 1441). -/
theorem sjrpPolicyMatches_iff_mem_Icc {costNN costBenchmark : ℝ} (hN : 0 < costNN) :
    sjrpPolicyMatches costNN costBenchmark ↔
      (99 / 100 : ℝ) * costNN ≤ costBenchmark ∧ costBenchmark ≤ (101 / 100 : ℝ) * costNN := by
  rw [sjrpPolicyMatches_iff, div_le_iff₀ hN, abs_le]
  exact ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨hN, by linarith, by linarith⟩⟩

/-- Equivalent strict inequality characterization of `sjrpPolicyBeats` for `0 < costNN`
(`sec:computational_results`, `minor1.tex` line 1445). -/
theorem sjrpPolicyBeats_iff_lt {costNN costBenchmark : ℝ} (hN : 0 < costNN) :
    sjrpPolicyBeats costNN costBenchmark ↔ (101 / 100 : ℝ) * costNN < costBenchmark := by
  rw [sjrpPolicyBeats_iff, lt_div_iff₀ hN]
  exact ⟨fun ⟨_, hlt⟩ ↦ by linarith, fun hlt ↦ ⟨hN, by linarith⟩⟩

/-- Relative-gap characterization of `sjrpPolicyMatches` when the benchmark cost is written as
`costNN * (1 + g)` (`sec:computational_results`, `minor1.tex` line 1441). -/
theorem sjrpPolicyMatches_mul_one_add_iff {costNN g : ℝ} (hN : 0 < costNN) :
    sjrpPolicyMatches costNN (costNN * (1 + g)) ↔ |g| ≤ 1 / 100 := by
  simp only [sjrpPolicyMatches_iff, hN, true_and]
  have hdiff : costNN * (1 + g) - costNN = costNN * g := by ring
  rw [hdiff, abs_mul, abs_of_pos hN, mul_div_cancel_left₀ _ hN.ne']

/-- Relative-gap characterization of `sjrpPolicyBeats` when the benchmark cost is written as
`costNN * (1 + g)` (`sec:computational_results`, `minor1.tex` line 1445). -/
theorem sjrpPolicyBeats_mul_one_add_iff {costNN g : ℝ} (hN : 0 < costNN) :
    sjrpPolicyBeats costNN (costNN * (1 + g)) ↔ 1 / 100 < g := by
  simp only [sjrpPolicyBeats_iff, hN, true_and]
  have hdiff : costNN * (1 + g) - costNN = costNN * g := by ring
  rw [hdiff, mul_div_cancel_left₀ _ hN.ne']

/-- A benchmark policy strictly beaten by the NN policy (`sjrpPolicyBeats`) cannot simultaneously
match it (`sjrpPolicyMatches`) (`sec:computational_results`, `minor1.tex` lines 1441, 1445). -/
theorem sjrpPolicyBeats_not_matches {costNN costBenchmark : ℝ}
    (hbeats : sjrpPolicyBeats costNN costBenchmark) :
    ¬ sjrpPolicyMatches costNN costBenchmark := by
  intro hmatch
  have hN : 0 < costNN := (sjrpPolicyBeats_iff costNN costBenchmark).mp hbeats |>.1
  have h1 := (sjrpPolicyBeats_iff_lt hN).mp hbeats
  have h2 := ((sjrpPolicyMatches_iff_mem_Icc hN).mp hmatch).2
  linarith

/-- Trichotomy for relative cost comparison when `0 < costNN`: either the benchmark beats NN
by more than `1%`, NN matches the benchmark within `1%`, or NN beats the benchmark by more
than `1%` (`sec:computational_results`, `minor1.tex` lines 1441, 1445). -/
theorem sjrpPolicy_comparison_trichotomy {costNN costBenchmark : ℝ} (hN : 0 < costNN) :
    costBenchmark < (99 / 100 : ℝ) * costNN ∨
      sjrpPolicyMatches costNN costBenchmark ∨
      sjrpPolicyBeats costNN costBenchmark := by
  rcases lt_or_ge costBenchmark ((99 / 100 : ℝ) * costNN) with hlt | hge
  · exact Or.inl hlt
  · rcases le_or_gt costBenchmark ((101 / 100 : ℝ) * costNN) with hle | hgt
    · exact Or.inr (Or.inl ((sjrpPolicyMatches_iff_mem_Icc hN).mpr ⟨hge, hle⟩))
    · exact Or.inr (Or.inr ((sjrpPolicyBeats_iff_lt hN).mpr hgt))

/-- Verification of the base-case 2-dimensional benchmark comparison claims (`tab:2d_results`,
`minor1.tex` line 1778): NN (`2940.87`) matches MDP (`-0.21%`) and Can-Order (`0.77%`), and beats
`(Q, S)` (`9.66%`), Independent `(s, S)` (`14.95%`), and `(R, S)` (`47.27%`). -/
theorem twoDim_baseCase_benchmarks :
    sjrpPolicyMatches 2940.87 (2940.87 * (1 + (-0.0021))) ∧
      sjrpPolicyMatches 2940.87 (2940.87 * (1 + 0.0077)) ∧
      sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.0966)) ∧
      sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.1495)) ∧
      sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.4727)) ∧
      ¬ sjrpPolicyMatches 2940.87 (2940.87 * (1 + 0.0966)) := by
  have hN : (0 : ℝ) < 2940.87 := by norm_num
  have hm1 : sjrpPolicyMatches 2940.87 (2940.87 * (1 + (-0.0021))) :=
    (sjrpPolicyMatches_mul_one_add_iff hN).mpr (by norm_num)
  have hm2 : sjrpPolicyMatches 2940.87 (2940.87 * (1 + 0.0077)) :=
    (sjrpPolicyMatches_mul_one_add_iff hN).mpr (by norm_num)
  have hb1 : sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.0966)) :=
    (sjrpPolicyBeats_mul_one_add_iff hN).mpr (by norm_num)
  have hb2 : sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.1495)) :=
    (sjrpPolicyBeats_mul_one_add_iff hN).mpr (by norm_num)
  have hb3 : sjrpPolicyBeats 2940.87 (2940.87 * (1 + 0.4727)) :=
    (sjrpPolicyBeats_mul_one_add_iff hN).mpr (by norm_num)
  exact ⟨hm1, hm2, hb1, hb2, hb3, sjrpPolicyBeats_not_matches hb1⟩

/-- Verification of §7's low-dimensional claim (`minor1.tex` line 1470, `tab:2d_results`
lines 1778–1784): across all seven 2-dimensional test instances (Base Case, Low CV, High CV,
`c_0 = 20`, `c_0 = 100`, `p = 10`, and `p = 100`), the NN policy matches the optimal MDP solution
within `1%`. -/
theorem twoDim_allInstances_match_mdp :
    sjrpPolicyMatches 2940.87 (2940.87 * (1 + (-0.0021))) ∧
      sjrpPolicyMatches 2606.97 (2606.97 * (1 + (-0.0001))) ∧
      sjrpPolicyMatches 3236.72 (3236.72 * (1 + (-0.0069))) ∧
      sjrpPolicyMatches 2066.99 (2066.99 * (1 + (-0.0008))) ∧
      sjrpPolicyMatches 3934.66 (3934.66 * (1 + (-0.0015))) ∧
      sjrpPolicyMatches 2589.48 (2589.48 * (1 + (-0.0068))) ∧
      sjrpPolicyMatches 3071.26 (3071.26 * (1 + (-0.0004))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (sjrpPolicyMatches_mul_one_add_iff (by norm_num)).mpr (by norm_num)

end CanOrderAndComparisons

end Papers.arxiv_2511_11830

end
