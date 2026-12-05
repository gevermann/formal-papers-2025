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

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.CDF
public import Papers.arxiv_2507_20702.BidCurveDerivation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous CDF Bid Curve, Perfect Information Dominance, and Gray Consumption

Formalizes the continuous-distribution bid-price curve and proves via the layer-cake theorem
(`MeasureTheory.Integrable.integral_eq_integral_Ioc_meas_le`) and `ProbabilityTheory.cdf` that
expected hydrogen value equals the integral of `price(q)` over `(0, x]`, yielding
profit-maximization optimality at crossing quantities. Also formalizes the single-scenario
(`S = 1`) specialization, nonnegativity and dominance of perfect-information realized profits,
and the green/gray consumption decomposition.

## Main declarations

- `Papers.arxiv_2507_20702.contBidPrice`, `contExpectedHydrogenValue`,
  `Papers.arxiv_2507_20702.contExpectedHydrogenValue_eq_integral_contBidPrice`,
  `Papers.arxiv_2507_20702.isMaxOn_contProfit_of_crossing`.
- `Papers.arxiv_2507_20702.pointScenario`, `realizedProfit`,
  `Papers.arxiv_2507_20702.realizedProfit_nonneg_of_mem_optimalQuantities`,
  `Papers.arxiv_2507_20702.realizedProfit_le_of_mem_optimalQuantities`,
  `Papers.arxiv_2507_20702.exists_negative_realizedProfit`.
- `Papers.arxiv_2507_20702.grayConsumption`, `greenConsumption`,
  `Papers.arxiv_2507_20702.greenConsumption_add_grayConsumption`,
  `Papers.arxiv_2507_20702.hydrogenValue_eq_green_add_gray`,
  `Papers.arxiv_2507_20702.grayConsumption_eq_zero_of_perfectInfo_gt`.

## Source correspondence

Formalizes Sections 2.2 (`Deriving electrolyzer bid curves`, eq. (4), lines 54–73), 2.3
(`Electrolyzer profits comparison`, lines 81–85, 145–150), and 2.4 (`Following the wind
production`, eq. (6), lines 152–165) of `arXiv:2507.20702` (`03_Results.tex`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2507_20702

/-! ### 1. Continuous Bid Curve and Layer-Cake Identity -/

/-- Continuous bid-price function `price(q) = η (π^gray + π^green (1 - F_{P^w}(q)))`. -/
noncomputable def contBidPrice {Ω : Type*} [MeasurableSpace Ω] (E : Electrolyzer)
    (μ : Measure Ω) (Pw : Ω → ℝ) (q : ℝ) : ℝ :=
  E.efficiency *
    (E.grayPrice + E.greenBonus * (1 - ProbabilityTheory.cdf (μ.map Pw) q))

/-- Definitional unfolding of `contBidPrice`. -/
theorem contBidPrice_def {Ω : Type*} [MeasurableSpace Ω] (E : Electrolyzer)
    (μ : Measure Ω) (Pw : Ω → ℝ) (q : ℝ) :
    contBidPrice E μ Pw q =
      E.efficiency *
        (E.grayPrice + E.greenBonus * (1 - ProbabilityTheory.cdf (μ.map Pw) q)) :=
  rfl

/-- Expected hydrogen value `𝔼[γ(x)] = ∫ ω, γ(P^w(ω), x) ∂μ` under a probability measure `μ`. -/
noncomputable def contExpectedHydrogenValue {Ω : Type*} [MeasurableSpace Ω] (E : Electrolyzer)
    (μ : Measure Ω) (Pw : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, hydrogenValue E (Pw ω) x ∂μ

/-- Definitional unfolding of `contExpectedHydrogenValue`. -/
theorem contExpectedHydrogenValue_def {Ω : Type*} [MeasurableSpace Ω] (E : Electrolyzer)
    (μ : Measure Ω) (Pw : Ω → ℝ) (x : ℝ) :
    contExpectedHydrogenValue E μ Pw x = ∫ ω, hydrogenValue E (Pw ω) x ∂μ := rfl

/-- Antitonicity (non-increasingness) of `contBidPrice E μ Pw` on `ℝ`. -/
theorem antitone_contBidPrice {Ω : Type*} [MeasurableSpace Ω] {E : Electrolyzer}
    (hE : E.IsPositive) (μ : Measure Ω) (Pw : Ω → ℝ) :
    Antitone (contBidPrice E μ Pw) := by
  intro q₁ q₂ hq
  rw [contBidPrice_def, contBidPrice_def]
  have hcdf := ProbabilityTheory.monotone_cdf (μ.map Pw) hq
  have hsub : 1 - ProbabilityTheory.cdf (μ.map Pw) q₂ ≤
      1 - ProbabilityTheory.cdf (μ.map Pw) q₁ := by linarith
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left hsub hE.greenBonus_pos.le]) hE.efficiency_pos.le

/-- Bounds `λ^gray ≤ contBidPrice E μ Pw q ≤ λ^green` for all `q : ℝ`. -/
theorem contBidPrice_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {E : Electrolyzer}
    (hE : E.IsPositive) (μ : Measure Ω) (Pw : Ω → ℝ) (q : ℝ) :
    contBidPrice E μ Pw q ∈ Set.Icc E.grayValue E.greenValue := by
  rw [Set.mem_Icc, contBidPrice_def, Electrolyzer.grayValue_def,
    Electrolyzer.greenValue_def]
  have h0 := ProbabilityTheory.cdf_nonneg (μ.map Pw) q
  have h1 := ProbabilityTheory.cdf_le_one (μ.map Pw) q
  have hη := hE.efficiency_pos.le
  have hgb := hE.greenBonus_pos.le
  have hsub0 : 0 ≤ 1 - ProbabilityTheory.cdf (μ.map Pw) q := by linarith
  have hsub1 : 1 - ProbabilityTheory.cdf (μ.map Pw) q ≤ 1 := by linarith
  have hlo : E.greenBonus * 0 ≤ E.greenBonus * (1 - ProbabilityTheory.cdf (μ.map Pw) q) :=
    mul_le_mul_of_nonneg_left hsub0 hgb
  have hhi : E.greenBonus * (1 - ProbabilityTheory.cdf (μ.map Pw) q) ≤ E.greenBonus * 1 :=
    mul_le_mul_of_nonneg_left hsub1 hgb
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hη,
    mul_le_mul_of_nonneg_left (by linarith) hη⟩

private lemma integrableOn_contBidPrice {Ω : Type*} [MeasurableSpace Ω] {E : Electrolyzer}
    (hE : E.IsPositive) (μ : Measure Ω) (Pw : Ω → ℝ) (a b : ℝ) :
    IntegrableOn (contBidPrice E μ Pw) (Set.Ioc a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have hm : Measurable (contBidPrice E μ Pw) :=
    measurable_const.mul (measurable_const.add (measurable_const.mul
      (measurable_const.sub (ProbabilityTheory.monotone_cdf (μ.map Pw)).measurable)))
  refine (integrable_const E.greenValue).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hb := contBidPrice_mem_Icc hE μ Pw q
  have hnn : 0 ≤ contBidPrice E μ Pw q := (Electrolyzer.grayValue_pos hE).le.trans hb.1
  rw [Real.norm_of_nonneg hnn]
  exact hb.2

/-- Layer-cake marginal-value identity: for any probability law `μ` of a.e. nonnegative renewable
generation `P^w` and any `x ≥ 0`, expected hydrogen value equals the integral of the continuous
bid-price curve over `(0, x]`, i.e., `𝔼[γ(P^w, x)] = ∫ q in (0, x], price(q)`. -/
theorem contExpectedHydrogenValue_eq_integral_contBidPrice {Ω : Type*} [MeasurableSpace Ω]
    {E : Electrolyzer} (hE : E.IsPositive) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Pw : Ω → ℝ} (hPw_meas : Measurable Pw) (hPw_nn : 0 ≤ᵐ[μ] Pw) {x : ℝ} (hx : 0 ≤ x) :
    contExpectedHydrogenValue E μ Pw x =
      ∫ q in Set.Ioc 0 x, contBidPrice E μ Pw q := by
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  have h_min_int : Integrable (fun ω ↦ min x (Pw ω)) μ := by
    refine (integrable_const x).mono' (measurable_const.min hPw_meas).aestronglyMeasurable ?_
    filter_upwards [hPw_nn] with ω hω
    rw [Real.norm_of_nonneg (le_min hx hω)]
    exact min_le_left _ _
  have h_min_nn : 0 ≤ᵐ[μ] fun ω ↦ min x (Pw ω) := by
    filter_upwards [hPw_nn] with ω hω using le_min hx hω
  have h_min_le : (fun ω ↦ min x (Pw ω)) ≤ᵐ[μ] fun _ ↦ x :=
    ae_of_all _ fun ω ↦ min_le_left _ _
  have h_layer : ∫ ω, min x (Pw ω) ∂μ =
      ∫ q in Set.Ioc 0 x, (1 - ProbabilityTheory.cdf (μ.map Pw) q) := by
    rw [h_min_int.integral_eq_integral_Ioc_meas_le h_min_nn h_min_le]
    have h_eq1 : ∫ q in Set.Ioc 0 x, μ.real {ω | q ≤ min x (Pw ω)} =
        ∫ q in Set.Ioc 0 x, μ.real {ω | q ≤ Pw ω} := by
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
      congr 1; ext ω
      simp [le_min_iff, hq.2]
    have h_eq2 : ∫ q in Set.Ioc 0 x, μ.real {ω | q ≤ Pw ω} =
        ∫ q in Set.Ioc 0 x, μ.real {ω | q < Pw ω} := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (meas_le_ae_eq_meas_lt μ volume Pw)] with q hq
      exact congrArg ENNReal.toReal hq
    have h_eq3 : ∀ q : ℝ, μ.real {ω | q < Pw ω} = 1 - ProbabilityTheory.cdf (μ.map Pw) q := by
      intro q
      have hset : {ω | q < Pw ω} = (Pw ⁻¹' Set.Iic q)ᶜ := by
        ext ω; simp [not_le]
      rw [hset, measureReal_compl (hPw_meas measurableSet_Iic), probReal_univ,
        ← map_measureReal_apply hPw_meas measurableSet_Iic,
        ← ProbabilityTheory.cdf_eq_real]
    rw [h_eq1, h_eq2]
    exact setIntegral_congr_fun measurableSet_Ioc fun q _ ↦ h_eq3 q
  have h_decomp : contExpectedHydrogenValue E μ Pw x =
      E.grayValue * x + E.greenSlope * ∫ ω, min x (Pw ω) ∂μ := by
    rw [contExpectedHydrogenValue_def]
    simp_rw [hydrogenValue_eq_gray_add_min hSlope]
    rw [integral_add (integrable_const _) (h_min_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  rw [h_decomp, h_layer]
  have h_const : E.grayValue * x = ∫ _ in Set.Ioc 0 x, E.grayValue := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hx, sub_zero, smul_eq_mul, mul_comm]
  have h_int1 : IntegrableOn (fun _ : ℝ ↦ E.grayValue) (Set.Ioc 0 x) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 x)) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    exact integrable_const _
  have h_int2 : IntegrableOn (fun q ↦ E.greenSlope * (1 - ProbabilityTheory.cdf (μ.map Pw) q))
      (Set.Ioc 0 x) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 x)) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    have hm : Measurable (fun q ↦ 1 - ProbabilityTheory.cdf (μ.map Pw) q) :=
      measurable_const.sub (ProbabilityTheory.monotone_cdf (μ.map Pw)).measurable
    have hi : IntegrableOn (fun q ↦ 1 - ProbabilityTheory.cdf (μ.map Pw) q) (Set.Ioc 0 x) volume :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        have h0 := ProbabilityTheory.cdf_nonneg (μ.map Pw) q
        have h1 := ProbabilityTheory.cdf_le_one (μ.map Pw) q
        rw [Real.norm_of_nonneg (by linarith)]
        linarith)
    exact hi.const_mul _
  rw [h_const, ← integral_const_mul, ← integral_add h_int1 h_int2]
  refine setIntegral_congr_fun measurableSet_Ioc fun q _ ↦ ?_
  rw [contBidPrice_def, Electrolyzer.grayValue_def, Electrolyzer.greenSlope_def]
  ring

/-- Continuous bid-curve optimality: any quantity `p ∈ [0, P^h]` where `contBidPrice` crosses
`λ^DA` (`λ^DA ≤ price(q)` on `(0, p)` and `price(q) ≤ λ^DA` on `(p, P^h)`) maximizes the
continuous expected profit `𝔼[γ(P^w, x)] - λ^DA x` over `[0, P^h]`. -/
theorem isMaxOn_contProfit_of_crossing {Ω : Type*} [MeasurableSpace Ω] {E : Electrolyzer}
    (hE : E.IsPositive) (μ : Measure Ω) [IsProbabilityMeasure μ] {Pw : Ω → ℝ}
    (hPw_meas : Measurable Pw) (hPw_nn : 0 ≤ᵐ[μ] Pw) {lamDA p : ℝ}
    (hp : p ∈ Set.Icc 0 E.capacity)
    (hle : ∀ q ∈ Set.Ioo 0 p, lamDA ≤ contBidPrice E μ Pw q)
    (hge : ∀ q ∈ Set.Ioo p E.capacity, contBidPrice E μ Pw q ≤ lamDA) :
    IsMaxOn (fun x ↦ contExpectedHydrogenValue E μ Pw x - lamDA * x) (Set.Icc 0 E.capacity) p := by
  intro x hx
  change contExpectedHydrogenValue E μ Pw x - lamDA * x ≤
    contExpectedHydrogenValue E μ Pw p - lamDA * p
  rw [contExpectedHydrogenValue_eq_integral_contBidPrice hE μ hPw_meas hPw_nn hx.1,
    contExpectedHydrogenValue_eq_integral_contBidPrice hE μ hPw_meas hPw_nn hp.1]
  have hfin : ∀ a b : ℝ, IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := fun a b ↦
    ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  have h_sub_eq : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (∫ q in Set.Ioc 0 v, contBidPrice E μ Pw q) - lamDA * v -
        ((∫ q in Set.Ioc 0 u, contBidPrice E μ Pw q) - lamDA * u) =
      ∫ q in Set.Ioo u v, (contBidPrice E μ Pw q - lamDA) := by
    intro u v hu0 huv
    have hunion : Set.Ioc 0 v = Set.Ioc 0 u ∪ Set.Ioc u v :=
      (Set.Ioc_union_Ioc_eq_Ioc hu0 huv).symm
    have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioc u v) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint := setIntegral_union hdisj measurableSet_Ioc
      (integrableOn_contBidPrice hE μ Pw 0 u) (integrableOn_contBidPrice hE μ Pw u v)
    rw [← hunion] at hint
    have hconst : lamDA * (v - u) = ∫ _ in Set.Ioc u v, lamDA := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le huv, smul_eq_mul, mul_comm]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ lamDA) (Set.Ioc u v) volume := by
      have := hfin u v
      exact integrable_const _
    rw [hint, show (∫ q in Set.Ioc 0 u, contBidPrice E μ Pw q) +
        (∫ q in Set.Ioc u v, contBidPrice E μ Pw q) - lamDA * v -
        ((∫ q in Set.Ioc 0 u, contBidPrice E μ Pw q) - lamDA * u) =
        (∫ q in Set.Ioc u v, contBidPrice E μ Pw q) - lamDA * (v - u) by ring,
      hconst, ← integral_sub (integrableOn_contBidPrice hE μ Pw u v) hint_c,
      integral_Ioc_eq_integral_Ioo]
  rcases le_total x p with hxp | hpx
  · have hdiff := h_sub_eq x p hx.1 hxp
    have hnn : 0 ≤ ∫ q in Set.Ioo x p, (contBidPrice E μ Pw q - lamDA) := by
      refine setIntegral_nonneg measurableSet_Ioo fun q hq ↦ ?_
      exact sub_nonneg.mpr (hle q ⟨lt_of_le_of_lt hx.1 hq.1, hq.2⟩)
    linarith
  · have hdiff := h_sub_eq p x hp.1 hpx
    have hneg_nn : 0 ≤ ∫ q in Set.Ioo p x, (lamDA - contBidPrice E μ Pw q) := by
      refine setIntegral_nonneg measurableSet_Ioo fun q hq ↦ ?_
      exact sub_nonneg.mpr (hge q ⟨hq.1, lt_of_lt_of_le hq.2 hx.2⟩)
    have hint_neg : ∫ q in Set.Ioo p x, (lamDA - contBidPrice E μ Pw q) =
        -(∫ q in Set.Ioo p x, (contBidPrice E μ Pw q - lamDA)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun q _ ↦ by ring
    linarith

/-! ### 2. Single-Scenario Specialization and Perfect-Information Dominance -/

/-- Single-scenario distribution (`S = 1`) representing either the point forecast `P̂^w` or perfect
information realization `P̃^w`. -/
def pointScenario (pRES : ℝ) : GreenScenarios 1 where
  level := fun _ ↦ pRES
  prob := fun _ ↦ 1

/-- Definitional unfolding of `pointScenario`. -/
theorem pointScenario_level (pRES : ℝ) (s : Fin 1) : (pointScenario pRES).level s = pRES := rfl

/-- Definitional unfolding of `pointScenario` weight. -/
theorem pointScenario_prob (pRES : ℝ) (s : Fin 1) : (pointScenario pRES).prob s = 1 := rfl

/-- Ordered admissibility of `pointScenario pRES` whenever `0 ≤ pRES ≤ cap`. -/
theorem pointScenario_isOrderedDist {cap pRES : ℝ} (h0 : 0 ≤ pRES) (hcap : pRES ≤ cap) :
    (pointScenario pRES).IsOrderedDist cap := by
  rw [GreenScenarios.isOrderedDist_iff]
  refine ⟨Nat.one_pos, ?_, fun _ ↦ ⟨h0, hcap⟩, fun _ ↦ zero_lt_one, ?_⟩
  · intro a b hab; exfalso; omega
  · simp [pointScenario]

/-- Realized hourly profit `γ(P̃^w, p) - λ^DA p` of a cleared quantity `p` against realized
renewable output `P̃^w` and day-ahead price `λ^DA`. -/
noncomputable def realizedProfit (E : Electrolyzer) (pRES lamDA p : ℝ) : ℝ :=
  hydrogenValue E pRES p - lamDA * p

/-- Definitional unfolding of `realizedProfit`. -/
theorem realizedProfit_def (E : Electrolyzer) (pRES lamDA p : ℝ) :
    realizedProfit E pRES lamDA p = hydrogenValue E pRES p - lamDA * p := rfl

/-- Two-step characterization of `optimalPrices` for `pointScenario P` (`0 < P < P^h`). -/
theorem optimalPrices_pointScenario {E : Electrolyzer} (hE : E.IsPositive) {pRES : ℝ}
    (hp : pRES ∈ Set.Ioo 0 E.capacity) :
    optimalPrices E (pointScenario pRES) 0 = Set.Ici E.greenValue ∧
    optimalPrices E (pointScenario pRES) pRES = Set.Icc E.grayValue E.greenValue ∧
    optimalPrices E (pointScenario pRES) E.capacity = Set.Iic E.grayValue := by
  have hG := pointScenario_isOrderedDist hp.1.le hp.2.le
  refine ⟨?_, ?_, ?_⟩
  · rw [optimalPrices_zero_eq hE hG]
    simp [pointScenario, hp.1.ne']
  · have hlev := optimalPrices_level_eq hE hG (s := 0) hp
    rw [pointScenario_level] at hlev
    rw [hlev]
    have hgw : greenWeight (pointScenario pRES) pRES = 0 := by
      rw [greenWeight_def]
      exact Finset.sum_eq_zero fun s hs ↦
        absurd (Finset.mem_filter.mp hs).2 (by simp [pointScenario])
    have hsp : stepPrice E (pointScenario pRES) 0 = E.greenValue := by
      have hf : (0 : Fin 1) = hG.firstIdx := rfl
      rw [hf, stepPrice_eq_greenValue_at_first E hG]
    rw [hgw, mul_zero, add_zero, hsp]
  · rw [optimalPrices_cap_eq hE hG]
    simp [pointScenario, hp.2.ne]

/-- Perfect-information nonnegativity: any schedule cleared under the perfect-information bid curve
achieves nonnegative realized profit in every hour. -/
theorem realizedProfit_nonneg_of_mem_optimalQuantities {E : Electrolyzer} (hE : E.IsPositive)
    {pRES lamDA p : ℝ} (hpRES : 0 ≤ pRES)
    (hp : p ∈ optimalQuantities E (pointScenario (min pRES E.capacity)) lamDA) :
    0 ≤ realizedProfit E pRES lamDA p := by
  have hG := pointScenario_isOrderedDist (le_min hpRES hE.capacity_pos.le) (min_le_right _ _)
  obtain ⟨hp_icc, hmax⟩ := (mem_optimalQuantities_iff_isMaxOn hE hG lamDA p).mp hp
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 E.capacity := ⟨le_rfl, hE.capacity_pos.le⟩
  have hle := hmax h0_mem
  change expectedHydrogenValue E (pointScenario (min pRES E.capacity)) 0 - lamDA * 0 ≤
    expectedHydrogenValue E (pointScenario (min pRES E.capacity)) p - lamDA * p at hle
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  have h_sat_0 : expectedHydrogenValue E (pointScenario (min pRES E.capacity)) 0 = 0 :=
    expectedHydrogenValue_zero E fun _ ↦ le_min hpRES hE.capacity_pos.le
  have h_sat_p : expectedHydrogenValue E (pointScenario (min pRES E.capacity)) p =
      hydrogenValue E pRES p := by
    rw [expectedHydrogenValue_def, Finset.univ_unique, Finset.sum_singleton]
    simp only [pointScenario, one_mul]
    exact hydrogenValue_saturate_eq hSlope hp_icc.2
  rw [realizedProfit_def]
  linarith

/-- Perfect-information upper bound: for every day-ahead price `λ^DA` and every alternative
feasible schedule `q ∈ [0, P^h]`, realized profit under `q` is at most the realized profit under
perfect information. -/
theorem realizedProfit_le_of_mem_optimalQuantities {E : Electrolyzer} (hE : E.IsPositive)
    {pRES lamDA p q : ℝ} (hpRES : 0 ≤ pRES) (hq : q ∈ Set.Icc 0 E.capacity)
    (hp : p ∈ optimalQuantities E (pointScenario (min pRES E.capacity)) lamDA) :
    realizedProfit E pRES lamDA q ≤ realizedProfit E pRES lamDA p := by
  have hG := pointScenario_isOrderedDist (le_min hpRES hE.capacity_pos.le) (min_le_right _ _)
  obtain ⟨hp_icc, hmax⟩ := (mem_optimalQuantities_iff_isMaxOn hE hG lamDA p).mp hp
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  have hle := hmax hq
  change expectedHydrogenValue E (pointScenario (min pRES E.capacity)) q - lamDA * q ≤
    expectedHydrogenValue E (pointScenario (min pRES E.capacity)) p - lamDA * p at hle
  have h_sat_q : expectedHydrogenValue E (pointScenario (min pRES E.capacity)) q =
      hydrogenValue E pRES q := by
    rw [expectedHydrogenValue_def, Finset.univ_unique, Finset.sum_singleton]
    simp only [pointScenario, one_mul]
    exact hydrogenValue_saturate_eq hSlope hq.2
  have h_sat_p : expectedHydrogenValue E (pointScenario (min pRES E.capacity)) p =
      hydrogenValue E pRES p := by
    rw [expectedHydrogenValue_def, Finset.univ_unique, Finset.sum_singleton]
    simp only [pointScenario, one_mul]
    exact hydrogenValue_saturate_eq hSlope hp_icc.2
  rw [realizedProfit_def, realizedProfit_def]
  linarith

/-- Concrete realization of negative hourly profit under forecast overestimation: when
`λ^gray < λ^DA` and realized wind falls short of scheduled consumption (`P̃^w = 0 < q`), realized
profit is strictly negative. -/
theorem exists_negative_realizedProfit {E : Electrolyzer} (hE : E.IsPositive) {lamDA q : ℝ}
    (hlam_lo : E.grayValue < lamDA) (hq : 0 < q) :
    realizedProfit E 0 lamDA q < 0 ∧
    ∃ p ∈ optimalQuantities E (pointScenario 0) lamDA,
      realizedProfit E 0 lamDA q < realizedProfit E 0 lamDA p := by
  have hneg : realizedProfit E 0 lamDA q < 0 := by
    rw [realizedProfit_def, hydrogenValue_of_lt hq, grayPiece_def, mul_zero, add_zero]
    nlinarith
  refine ⟨hneg, ?_⟩
  have hG := pointScenario_isOrderedDist le_rfl hE.capacity_pos.le
  obtain ⟨p, hp⟩ := nonempty_optimalQuantities hE hG lamDA
  have hnn := realizedProfit_nonneg_of_mem_optimalQuantities hE le_rfl (by
    simpa [min_eq_left hE.capacity_pos.le] using hp)
  exact ⟨p, hp, lt_of_lt_of_le hneg hnn⟩

/-! ### 3. Gray Consumption and Regulatory Distortion -/

/-- Excess ("gray") consumption above realized renewable production:
`P^gray = max(q - P̃^w, 0)`. -/
def grayConsumption (q pRES : ℝ) : ℝ := max (q - pRES) 0

/-- Time-matched ("green") consumption up to realized renewable production:
`P^green = min(q, P̃^w)`. -/
def greenConsumption (q pRES : ℝ) : ℝ := min q pRES

/-- Definitional unfolding of `grayConsumption`. -/
theorem grayConsumption_def (q pRES : ℝ) : grayConsumption q pRES = max (q - pRES) 0 := rfl

/-- Definitional unfolding of `greenConsumption`. -/
theorem greenConsumption_def (q pRES : ℝ) : greenConsumption q pRES = min q pRES := rfl

/-- Partition identity `P^green + P^gray = q`. -/
theorem greenConsumption_add_grayConsumption (q pRES : ℝ) :
    greenConsumption q pRES + grayConsumption q pRES = q := by
  rw [greenConsumption_def, grayConsumption_def]
  rcases le_total q pRES with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- Exact green/gray hydrogen revenue decomposition:
`γ(P^w, q) = λ^green · P^green(q, P^w) + λ^gray · P^gray(q, P^w)`. -/
theorem hydrogenValue_eq_green_add_gray {E : Electrolyzer} (hSlope : 0 ≤ E.greenSlope)
    (pRES q : ℝ) :
    hydrogenValue E pRES q =
      E.greenValue * greenConsumption q pRES + E.grayValue * grayConsumption q pRES := by
  rw [hydrogenValue_eq_gray_add_min hSlope, greenConsumption_def, grayConsumption_def,
    Electrolyzer.greenValue_eq_grayValue_add]
  rcases le_total q pRES with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- Zero-gray regime under perfect information: whenever `λ^DA > λ^gray`, a perfect-information
schedule never consumes more than the realized renewable production (`grayConsumption p P̃^w = 0`).
Equivalently, positive gray consumption under perfect information requires `λ^DA ≤ λ^gray`. -/
theorem grayConsumption_eq_zero_of_perfectInfo_gt {E : Electrolyzer} (hE : E.IsPositive)
    {pRES lamDA p : ℝ} (hpRES : 0 ≤ pRES) (hlam : E.grayValue < lamDA)
    (hp : p ∈ optimalQuantities E (pointScenario (min pRES E.capacity)) lamDA) :
    grayConsumption p pRES = 0 := by
  have hle_min : p ≤ min pRES E.capacity := by
    by_contra hgt
    have hlt : min pRES E.capacity < p := not_le.mp hgt
    let q : ℝ := min pRES E.capacity
    have hq_icc : q ∈ Set.Icc 0 E.capacity := ⟨le_min hpRES hE.capacity_pos.le, min_le_right _ _⟩
    have hdom := realizedProfit_le_of_mem_optimalQuantities hE hpRES hq_icc hp
    have hSlope := (Electrolyzer.greenSlope_pos hE).le
    have hp_icc : p ∈ Set.Icc 0 E.capacity := by
      have hG := pointScenario_isOrderedDist hq_icc.1 hq_icc.2
      exact ((mem_optimalQuantities_iff_isMaxOn hE hG lamDA p).mp hp).1
    have hvp : hydrogenValue E pRES p = E.grayValue * p + E.greenSlope * min pRES E.capacity := by
      rw [← hydrogenValue_saturate_eq hSlope hp_icc.2,
        hydrogenValue_of_lt hlt, grayPiece_def]
    have hvq : hydrogenValue E pRES q = E.greenValue * min pRES E.capacity := by
      rw [← hydrogenValue_saturate_eq hSlope hq_icc.2,
        hydrogenValue_of_le (le_rfl : q ≤ q), greenPiece_def]
    rw [realizedProfit_def, realizedProfit_def, hvp, hvq,
      Electrolyzer.greenValue_eq_grayValue_add] at hdom
    have : 0 ≤ (E.grayValue - lamDA) * (p - min pRES E.capacity) := by linarith
    have : (E.grayValue - lamDA) * (p - min pRES E.capacity) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlam) (sub_pos.mpr hlt)
    linarith
  rw [grayConsumption_def, max_eq_right (sub_nonpos.mpr (hle_min.trans (min_le_left _ _)))]

/-- Uncertainty distortion: in any hour where an uncertainty-aware schedule `q_scen` exceeds
`q_pt` and `q_pt ≥ P̃^w`, scenario bidding strictly increases gray consumption over both perfect
information (`0`) and point forecasting. -/
theorem grayConsumption_strict_distortion {q_pt q_scen pRES : ℝ}
    (h1 : pRES ≤ q_pt) (h2 : q_pt < q_scen) :
    0 ≤ grayConsumption q_pt pRES ∧
      grayConsumption q_pt pRES < grayConsumption q_scen pRES := by
  rw [grayConsumption_def, grayConsumption_def, max_eq_left (sub_nonneg.mpr h1),
    max_eq_left (sub_nonneg.mpr (h1.trans h2.le))]
  exact ⟨sub_nonneg.mpr h1, by linarith⟩

end Papers.arxiv_2507_20702
