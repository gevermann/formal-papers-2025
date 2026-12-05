module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Forsyth, Yuying Li, "Risk Measures
   for DC Pension Plan Decumulation", arXiv:2502.16364 (v1), https://arxiv.org/abs/2502.16364.
   Original paper copyright (c) 2025 the author(s) (with CRSP data-index notice copyright (c) 2024
   Center for Research in Security), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16364.OuterAttainment
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Rockafellar–Uryasev Bridge and Pareto Equivalence Between `EW-ES` and `EW-LS`

This module formalizes the Rockafellar–Uryasev wealth-tail duality, continuity-in-distribution
identities, inner-vs-outer supremum erratum analysis, pre-commitment `EW-ES` to `EW-LS`
equivalence, optimal control-set inclusion, and `(EW, LS)` / `(EW, ES)` Pareto efficiency for the
two-fund decumulation problem of Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension
Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Left-tail Rockafellar–Uryasev wealth bridge**: negation correspondence with
   `ProbabilityTheory.rockafellarUryasevObj`, upper bound and attainment at `wealthValueAtRisk`,
   and decomposition of `ewEsObjective` into `expectedWithdrawals`, `expectedShortfallWealth`,
   and expected terminal wealth.
2. **Continuity-in-distribution (`NullSingletonClass`) identities**: `probShortfall` as the CDF
   of terminal wealth, exact `α`-quantile identity at `wealthValueAtRisk`, first-order optimality
   for `ewEsAuxObjective`, conditional tail-mean formula for `expectedShortfallWealth`, and strict
   domination by `wealthValueAtRisk` and expected terminal wealth.
3. **Inner-supremum vs. outer-supremum comparison**: collapse of `ewEsLiteralInnerSupObjective` to
   `EW + (κ + ε) E[W_T]` and weak/strict separation from `ewEsObjective`.
4. **Outer interchange, `EW-ES` ↔ `EW-LS` equivalence, and Pareto efficiency**: forward and
   converse correspondences between `SolvesEwEs`, `SolvesOuterVar`, and `SolvesEwLs`, optimal
   control set inclusions, `restrictedLsDomain` membership, and Pareto undominatedness.

## Main declarations (in `namespace Papers.arxiv_2502_16364`)

* `TwoFundMarket.rockafellar_wealth_eq_neg_rockafellarUryasevObj`,
  `TwoFundMarket.linearShortfall_rockafellar_le`,
  `TwoFundMarket.linearShortfall_rockafellar_at_vaR`,
  `TwoFundMarket.isGreatest_range_rockafellar_wealth`, `TwoFundMarket.ewEsObjective_eq`,
  `TwoFundMarket.ewEsAuxObjective_eq_ewLsObjective_add`,
  `TwoFundMarket.ewEsObjective_eq_ewEsAuxObjective_vaR`
* `TwoFundMarket.probShortfall_eq_cdf_map_terminalWealth`,
  `TwoFundMarket.probShortfall_wealthValueAtRisk_eq`,
  `TwoFundMarket.probShortfall_eq_of_isMaxOn_ewEsAuxObjective`,
  `TwoFundMarket.expectedShortfallWealth_eq_cond_tail_mean`,
  `TwoFundMarket.expectedShortfallWealth_lt_wealthValueAtRisk`,
  `TwoFundMarket.expectedShortfallWealth_lt_integral_terminalWealth`
* `TwoFundMarket.ewEsLiteralInnerSupObjective_eq`,
  `TwoFundMarket.ewEsObjective_le_ewEsLiteralInnerSupObjective`,
  `TwoFundMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective_of_lt`,
  `TwoFundMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective`
* `TwoFundMarket.ewEsAuxObjective_le_ewEsObjective`, `TwoFundMarket.prop_time_i`,
  `TwoFundMarket.ewEsObjective_le_ewEsOuterObjective_vaR`, `TwoFundMarket.prop_time_i_of_unique`,
  `TwoFundMarket.probShortfall_of_solvesEwEs`, `TwoFundMarket.prop_time_ii`,
  `TwoFundMarket.probShortfall_of_solvesOuterVar_of_solvesEwLs`,
  `TwoFundMarket.optimalEsControlSet_subset_optimalLsControlSet`,
  `TwoFundMarket.mem_restrictedLsDomain_of_solvesEwEs`,
  `TwoFundMarket.optimalEsControlSet_subset_optimalRestrictedLsControlSet`,
  `TwoFundMarket.pareto_undominated_of_solvesEwLs`,
  `TwoFundMarket.pareto_undominated_of_solvesEwEs`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  expected shortfall definition, pre-commitment `EW-ES` problems, auxiliary and outer threshold
  optimization, shortfall probability and conditional tail-mean
  identities, equivalence
  between `EW-ES` and `EW-LS`, and control set inclusion.

## Formalization Notes

In `paper.tex` equation `\eqref{EW_ES_0}`, `\sup_{W'}` is printed inside `E[...]`, whereas the
`EW + \kappa ES` formulation, Rockafellar–Uryasev (2000), and `\eqref{EW_ES_1}` place `\sup_{W'}`
outside `E[...]`. Evaluating `\sup_{W'}` pointwise collapses the literal expression to
`EW + (\kappa + \varepsilon) E[W_T]` (`ewEsLiteralInnerSupObjective_eq`), strictly exceeding the
genuine `EW-ES` objective (`ewEsObjective_lt_ewEsLiteralInnerSupObjective`). Here `ewEsObjective`
formalizes `\sup_{W'} E[...]` as intended; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Left-tail Rockafellar–Uryasev wealth bridge -/

private theorem neg_min_sub_zero_eq_max (w Wprime : ℝ) :
    max (-w - -Wprime) 0 = -min (w - Wprime) 0 := by
  rcases le_total (w - Wprime) 0 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith), neg_zero]

private theorem isProb_map_neg_terminalWealth {m : TwoFundMarket}
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) :
    IsProbabilityMeasure (m.trajectoryMeasure.map fun ω ↦ -m.terminalWealth P x₀ ω) :=
  (Measure.isProbabilityMeasure_map_iff
    (m.measurable_terminalWealth hP x₀).neg.aemeasurable).mpr inferInstance

private theorem integrable_id_map_neg_terminalWealth {m : TwoFundMarket}
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) :
    Integrable id (m.trajectoryMeasure.map fun ω ↦ -m.terminalWealth P x₀ ω) :=
  (integrable_map_measure aestronglyMeasurable_id
    (m.measurable_terminalWealth hP x₀).neg.aemeasurable).mpr
    (m.integrable_terminalWealth hP x₀).neg

/-- Exact left-tail Rockafellar–Uryasev identity: for any admissible control `P`,
`Wprime + α⁻¹ * LS(Wprime)` equals `-rockafellarUryasevObj (map (-W_T)) (1 - α) (-Wprime)`. -/
theorem TwoFundMarket.rockafellar_wealth_eq_neg_rockafellarUryasevObj
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (α Wprime : ℝ) :
    Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P =
      -rockafellarUryasevObj
        (m.trajectoryMeasure.map fun ω ↦ -m.terminalWealth P x₀ ω) (1 - α) (-Wprime) := by
  have hmeas : Measurable (fun ω ↦ -m.terminalWealth P x₀ ω) :=
    (m.measurable_terminalWealth hP x₀).neg
  rw [rockafellarUryasevObj_apply, sub_sub_cancel, integral_map hmeas.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    show ∫ a, max (-m.terminalWealth P x₀ a - -Wprime) 0 ∂m.trajectoryMeasure =
      -m.linearShortfall x₀ Wprime P by
      rw [m.linearShortfall_apply, ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        neg_min_sub_zero_eq_max (m.terminalWealth P x₀ ω) Wprime)]
  ring

/-- Left-tail Rockafellar–Uryasev upper bound: `Wprime + α⁻¹ * LS(Wprime) ≤ ES_α(W_T)` for every
threshold `Wprime : ℝ` and `0 < α < 1`. -/
theorem TwoFundMarket.linearShortfall_rockafellar_le
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (Wprime : ℝ) :
    Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P ≤ m.expectedShortfallWealth x₀ α P := by
  have := isProb_map_neg_terminalWealth hP x₀
  have hle := expectedShortfall_le_rockafellarUryasevObj
    (integrable_id_map_neg_terminalWealth hP x₀) ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩ (-Wprime)
  rw [m.rockafellar_wealth_eq_neg_rockafellarUryasevObj hP x₀ α Wprime,
    m.expectedShortfallWealth_apply, rvExpectedShortfall_apply]
  exact neg_le_neg hle

/-- Left-tail Rockafellar–Uryasev attainment: `Wprime + α⁻¹ * LS(Wprime)` equals `ES_α(W_T)` at
`Wprime = m.wealthValueAtRisk x₀ α P`. -/
theorem TwoFundMarket.linearShortfall_rockafellar_at_vaR
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    m.wealthValueAtRisk x₀ α P + α⁻¹ * m.linearShortfall x₀ (m.wealthValueAtRisk x₀ α P) P =
      m.expectedShortfallWealth x₀ α P := by
  have := isProb_map_neg_terminalWealth hP x₀
  have hvar := rockafellarUryasevObj_valueAtRisk (integrable_id_map_neg_terminalWealth hP x₀)
    ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩
  rw [m.rockafellar_wealth_eq_neg_rockafellarUryasevObj hP x₀ α (m.wealthValueAtRisk x₀ α P),
    m.wealthValueAtRisk_apply, rvValueAtRisk_apply, neg_neg, hvar,
    m.expectedShortfallWealth_apply, rvExpectedShortfall_apply]

/-- Variational characterization of left-tail Expected Shortfall: `expectedShortfallWealth` is the
greatest value of `Wprime ↦ Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P` over `ℝ`. -/
theorem TwoFundMarket.isGreatest_range_rockafellar_wealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsGreatest
      (Set.range fun Wprime : ℝ ↦ Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P)
      (m.expectedShortfallWealth x₀ α P) :=
  ⟨⟨m.wealthValueAtRisk x₀ α P, m.linearShortfall_rockafellar_at_vaR hP x₀ hα0 hα1⟩, by
    rintro _ ⟨Wprime, rfl⟩; exact m.linearShortfall_rockafellar_le hP x₀ hα0 hα1 Wprime⟩

/-- Exact affine link between `ewEsAuxObjective` and `ewLsObjective` at penalty `κ / α`. -/
theorem TwoFundMarket.ewEsAuxObjective_eq_ewLsObjective_add
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    m.ewEsAuxObjective x₀ ε α κ Wprime P =
      m.ewLsObjective x₀ ε Wprime (κ / α) P + κ * Wprime := by
  rw [m.ewEsAuxObjective_eq hP, m.ewLsObjective_eq hP, div_eq_mul_inv]; ring

/-- Decomposition of the pre-commitment `EW-ES` objective into `expectedWithdrawals`,
`expectedShortfallWealth`, and expected terminal wealth for `0 < α < 1` and `0 ≤ κ`. -/
theorem TwoFundMarket.ewEsObjective_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) :
    m.ewEsObjective x₀ ε α κ P =
      m.expectedWithdrawals x₀ P + κ * m.expectedShortfallWealth x₀ α P +
        ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  rw [m.ewEsObjective_apply]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup (m.bddAbove_range_ewEsAuxObjective hP x₀ ε hα0 hα1.le hκ)
      ⟨m.wealthValueAtRisk x₀ α P, by
        dsimp only
        rw [m.ewEsAuxObjective_eq hP, m.linearShortfall_rockafellar_at_vaR hP x₀ hα0 hα1]⟩)
  rintro _ ⟨Wprime, rfl⟩; dsimp only; rw [m.ewEsAuxObjective_eq hP]
  linarith [mul_le_mul_of_nonneg_left (m.linearShortfall_rockafellar_le hP x₀ hα0 hα1 Wprime) hκ]

/-- For any admissible control `P`, `0 < α < 1`, and `0 ≤ κ`, the outer threshold supremum in
`ewEsObjective` is attained at `m.wealthValueAtRisk x₀ α P`. -/
theorem TwoFundMarket.ewEsObjective_eq_ewEsAuxObjective_vaR
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) :
    m.ewEsObjective x₀ ε α κ P =
      m.ewEsAuxObjective x₀ ε α κ (m.wealthValueAtRisk x₀ α P) P := by
  rw [m.ewEsObjective_eq hP x₀ ε hα0 hα1 hκ, m.ewEsAuxObjective_eq hP,
    m.linearShortfall_rockafellar_at_vaR hP x₀ hα0 hα1]

/-! ### Continuity-in-distribution (`NullSingletonClass`) identities -/

private theorem map_neg_terminalWealth_eq_neg {m : TwoFundMarket}
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) :
    m.trajectoryMeasure.map (fun ω ↦ -m.terminalWealth P x₀ ω) =
      (m.trajectoryMeasure.map (m.terminalWealth P x₀)).neg := by
  rw [Measure.neg_def, Measure.map_map measurable_neg (m.measurable_terminalWealth hP x₀)]; rfl

private theorem nullSingletonClass_neg_of_nullSingletonClass {ν : Measure ℝ}
    (hns : NullSingletonClass ν) : NullSingletonClass ν.neg := ⟨fun x ↦ by
  have := hns
  rw [Measure.neg_def, Measure.map_apply measurable_neg (measurableSet_singleton x),
    show (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} from by ext y; simp]
  exact measure_singleton (-x)⟩

/-- Under `NullSingletonClass` of the terminal-wealth distribution, `m.probShortfall x₀ Wbar P`
equals the cumulative distribution function `cdf (m.trajectoryMeasure.map (terminalWealth))`. -/
theorem TwoFundMarket.probShortfall_eq_cdf_map_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (Wbar : ℝ)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.probShortfall x₀ Wbar P = cdf (m.trajectoryMeasure.map (m.terminalWealth P x₀)) Wbar := by
  let ν := m.trajectoryMeasure.map (m.terminalWealth P x₀)
  have hmeas := m.measurable_terminalWealth hP x₀
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    inferInstance
  have : NullSingletonClass ν := hns
  rw [m.probShortfall_apply, cdf_eq_real, Measure.real, Measure.real,
    show m.trajectoryMeasure {ω | m.terminalWealth P x₀ ω < Wbar} = ν (Iio Wbar) from
      (Measure.map_apply hmeas measurableSet_Iio).symm, measure_congr (Iio_ae_eq_Iic (μ := ν))]

/-- Under `NullSingletonClass` of the terminal-wealth law, the shortfall probability below
`m.wealthValueAtRisk x₀ α P` equals `α`. -/
theorem TwoFundMarket.probShortfall_wealthValueAtRisk_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.probShortfall x₀ (m.wealthValueAtRisk x₀ α P) P = α := by
  let ν := m.trajectoryMeasure.map (m.terminalWealth P x₀)
  have hmeas := m.measurable_terminalWealth hP x₀
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    inferInstance
  have : IsProbabilityMeasure ν.neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hns_neg : NullSingletonClass ν.neg := nullSingletonClass_neg_of_nullSingletonClass hns
  have : NullSingletonClass ν := hns
  let q := ν.neg.quantile (1 - α)
  have hq_cdf := Measure.cdf_quantile_of_noAtoms ν.neg (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  have hneg_cdf :=
    Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-q) : ν {-q} = 0)
  rw [show m.wealthValueAtRisk x₀ α P = -q by
      rw [m.wealthValueAtRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply,
        map_neg_terminalWealth_eq_neg hP x₀],
    m.probShortfall_eq_cdf_map_terminalWealth hP x₀ (-q) hns]
  linarith

private theorem sub_min_le_indicator_const (w Wprime h : ℝ) (hh : 0 ≤ h) :
    min (w - Wprime) 0 - min (w - (Wprime + h)) 0 ≤
      (Iic (Wprime + h)).indicator (fun _ ↦ h) w := by
  rw [Set.indicator_apply]; split_ifs with hw
  · rcases le_total (w - Wprime) 0 with hw1 | hw1
    · rw [min_eq_left hw1, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right hw1, min_eq_left (by linarith [mem_Iic.mp hw])]; linarith
  · have hlt : Wprime + h < w := lt_of_not_ge hw
    rw [min_eq_right (by linarith), min_eq_right (by linarith), sub_zero]

private theorem indicator_const_le_min_sub (w Wprime h : ℝ) (hh : 0 ≤ h) :
    (Iic (Wprime - h)).indicator (fun _ ↦ h) w ≤
      min (w - (Wprime - h)) 0 - min (w - Wprime) 0 := by
  rw [Set.indicator_apply]; split_ifs with hw
  · have hw' : w ≤ Wprime - h := mem_Iic.mp hw
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]; linarith
  · have hmin : min (w - Wprime) 0 ≤ min (w - (Wprime - h)) 0 := min_le_min (by linarith) le_rfl
    linarith

/-- First-order characterization of optimal Rockafellar–Uryasev thresholds under atomless
terminal wealth: any global maximizer `Wprime` of `W' ↦ m.ewEsAuxObjective x₀ ε α κ W' P`
satisfies `m.probShortfall x₀ Wprime P = α` (`\eqref{PCEE_props_1}`). -/
theorem TwoFundMarket.probShortfall_eq_of_isMaxOn_ewEsAuxObjective
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ Wprime : ℝ} (hα0 : 0 < α) (hκ : 0 < κ)
    (hmax : IsMaxOn (fun W' ↦ m.ewEsAuxObjective x₀ ε α κ W' P) Set.univ Wprime)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.probShortfall x₀ Wprime P = α := by
  let W := m.terminalWealth P x₀
  let ν := m.trajectoryMeasure.map W
  have hmeas := m.measurable_terminalWealth hP x₀
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    inferInstance
  have : NullSingletonClass ν := hns
  have hcont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hint_ls : ∀ u : ℝ, Integrable (fun ω ↦ min (W ω - u) 0) m.trajectoryMeasure := fun u ↦ by
    have h := m.integrable_payoffLS_terminalWealth hP x₀ u; simp_rw [payoffLS_apply] at h; exact h
  have hrock_le : ∀ u : ℝ, u + α⁻¹ * m.linearShortfall x₀ u P ≤
      Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P := fun u ↦ by
    have hle_obj := isMaxOn_iff.mp hmax u (mem_univ u)
    rw [m.ewEsAuxObjective_eq hP, m.ewEsAuxObjective_eq hP] at hle_obj
    exact (mul_le_mul_iff_right₀ hκ).mp (by linarith)
  have hright : ∀ h : ℝ, 0 < h → α ≤ cdf ν (Wprime + h) := fun h hh ↦ by
    have hs : MeasurableSet (W ⁻¹' Iic (Wprime + h)) := measurableSet_Iic.preimage hmeas
    have hdiff_le : m.linearShortfall x₀ Wprime P - m.linearShortfall x₀ (Wprime + h) P ≤
        cdf ν (Wprime + h) * h := by
      rw [m.linearShortfall_apply, m.linearShortfall_apply,
        ← integral_sub (hint_ls Wprime) (hint_ls (Wprime + h)),
        Measure.cdf_map m.trajectoryMeasure W hmeas.aemeasurable,
        ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hs]
      exact integral_mono ((hint_ls Wprime).sub (hint_ls (Wprime + h)))
        ((integrable_const h).indicator hs)
        fun ω ↦ sub_min_le_indicator_const (W ω) Wprime h hh.le
    have hmul := mul_le_mul_of_nonneg_left (show h ≤ α⁻¹ * (m.linearShortfall x₀ Wprime P -
      m.linearShortfall x₀ (Wprime + h) P) by linarith [hrock_le (Wprime + h)]) hα0.le
    rw [← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul
    exact (mul_le_mul_iff_left₀ hh).mp (by linarith)
  have hleft : ∀ h : ℝ, 0 < h → cdf ν (Wprime - h) ≤ α := fun h hh ↦ by
    have hs : MeasurableSet (W ⁻¹' Iic (Wprime - h)) := measurableSet_Iic.preimage hmeas
    have hle_diff : cdf ν (Wprime - h) * h ≤
        m.linearShortfall x₀ (Wprime - h) P - m.linearShortfall x₀ Wprime P := by
      rw [m.linearShortfall_apply, m.linearShortfall_apply,
        ← integral_sub (hint_ls (Wprime - h)) (hint_ls Wprime),
        Measure.cdf_map m.trajectoryMeasure W hmeas.aemeasurable,
        ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hs]
      exact integral_mono ((integrable_const h).indicator hs)
        ((hint_ls (Wprime - h)).sub (hint_ls Wprime)) fun ω ↦
          indicator_const_le_min_sub (W ω) Wprime h hh.le
    have hmul := mul_le_mul_of_nonneg_left (show α⁻¹ * (m.linearShortfall x₀ (Wprime - h) P -
      m.linearShortfall x₀ Wprime P) ≤ h by linarith [hrock_le (Wprime - h)]) hα0.le
    rw [← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul
    exact (mul_le_mul_iff_left₀ hh).mp (by linarith)
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop)
  rw [m.probShortfall_eq_cdf_map_terminalWealth hP x₀ Wprime hns]
  exact le_antisymm
    (le_of_tendsto (hcont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub ht0))
      (Filter.Eventually.of_forall fun n ↦ hleft _ (by positivity)))
    (ge_of_tendsto (hcont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0))
      (Filter.Eventually.of_forall fun n ↦ hright _ (by positivity)))

private theorem rockafellar_eq_cond_tail_mean_of_probShortfall_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α Wprime : ℝ} (hα0 : 0 < α) (hprob : m.probShortfall x₀ Wprime P = α) :
    Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P =
      α⁻¹ * ∫ ω in {ω | m.terminalWealth P x₀ ω < Wprime},
        m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  let W := m.terminalWealth P x₀
  let S : Set (Fin m.steps → StepShock) := {ω | W ω < Wprime}
  have hS : MeasurableSet S := measurableSet_Iio.preimage (m.measurable_terminalWealth hP x₀)
  have hpt : (fun ω ↦ min (W ω - Wprime) 0) = S.indicator (fun ω ↦ W ω - Wprime) := by
    ext ω; rw [Set.indicator_apply]; split_ifs with hω
    · exact min_eq_left (sub_nonpos.mpr (le_of_lt hω))
    · exact min_eq_right (sub_nonneg.mpr (not_lt.mp hω))
  have hls : m.linearShortfall x₀ Wprime P =
      (∫ ω in S, W ω ∂m.trajectoryMeasure) - α * Wprime := by
    rw [m.linearShortfall_apply, hpt, integral_indicator hS,
      integral_sub (m.integrable_terminalWealth hP x₀).integrableOn
        (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      show m.trajectoryMeasure.real S = α by simpa [S, W, m.probShortfall_apply] using hprob]
  rw [hls, mul_sub, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]; ring

/-- Conditional tail-mean identity (`\eqref{def:ES}` and `\eqref{equiv_1}`): under
`NullSingletonClass` and `m.probShortfall x₀ Wprime P = α` with `0 < α < 1`, both
`Wprime + α⁻¹ * linearShortfall` and `expectedShortfallWealth` equal the worst-`α` conditional
mean `α⁻¹ * ∫_{W_T < Wprime} W_T`. -/
theorem TwoFundMarket.expectedShortfallWealth_eq_cond_tail_mean
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α Wprime : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hprob : m.probShortfall x₀ Wprime P = α)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    (Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P =
        α⁻¹ * ∫ ω in {ω | m.terminalWealth P x₀ ω < Wprime},
          m.terminalWealth P x₀ ω ∂m.trajectoryMeasure) ∧
      Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P = m.expectedShortfallWealth x₀ α P := by
  have h1 := rockafellar_eq_cond_tail_mean_of_probShortfall_eq hP x₀ hα0 hprob
  refine ⟨h1, ?_⟩
  let W := m.terminalWealth P x₀
  let ν := m.trajectoryMeasure.map W
  let Wstar := m.wealthValueAtRisk x₀ α P
  have hmeas := m.measurable_terminalWealth hP x₀
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
    inferInstance
  have : NullSingletonClass ν := hns
  have hprob_star := m.probShortfall_wealthValueAtRisk_eq hP x₀ hα0 hα1 hns
  have h2 := rockafellar_eq_cond_tail_mean_of_probShortfall_eq hP x₀ hα0 hprob_star
  have hcdf_eq : cdf ν Wprime = cdf ν Wstar := by
    rw [← m.probShortfall_eq_cdf_map_terminalWealth hP x₀ Wprime hns,
      ← m.probShortfall_eq_cdf_map_terminalWealth hP x₀ Wstar hns, hprob, hprob_star]
  have hcdf_ab : cdf ν (min Wprime Wstar) = cdf ν (max Wprime Wstar) := by
    rcases le_total Wprime Wstar with h | h <;> simp [h, hcdf_eq]
  have hIcc_null : ν (Icc (min Wprime Wstar) (max Wprime Wstar)) = 0 :=
    measure_mono_null (fun x hx ↦ hx.1.eq_or_lt.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr
      ⟨h, hx.2⟩) (measure_union_null (measure_singleton _)
        (show ν (Ioc (min Wprime Wstar) (max Wprime Wstar)) = 0 by
          rw [← measureReal_eq_zero_iff, Measure.measureReal_Ioc_eq_cdf_sub ν min_le_max,
            hcdf_ab, sub_self]))
  have hae_set : ({ω | W ω < Wprime} : Set _) =ᵐ[m.trajectoryMeasure] {ω | W ω < Wstar} := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      ((Measure.map_apply hmeas measurableSet_Icc).symm ▸ hIcc_null)
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc] at hω ⊢
    by_cases h1 : W ω < Wprime <;> by_cases h2 : W ω < Wstar
    · exact absurd ⟨fun _ ↦ h2, fun _ ↦ h1⟩ hω
    · exact ⟨(min_le_right _ _).trans (not_lt.mp h2), h1.le.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (not_lt.mp h1), h2.le.trans (le_max_right _ _)⟩
    · exact absurd ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩ hω
  rw [h1, setIntegral_congr_set hae_set, ← h2,
    m.linearShortfall_rockafellar_at_vaR hP x₀ hα0 hα1]

private theorem setIntegral_lt_mul_of_probShortfall_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α Wprime : ℝ} (hα0 : 0 < α) (hprob : m.probShortfall x₀ Wprime P = α) :
    ∫ ω in {ω | m.terminalWealth P x₀ ω < Wprime},
        m.terminalWealth P x₀ ω ∂m.trajectoryMeasure < α * Wprime := by
  let W := m.terminalWealth P x₀
  let S : Set (Fin m.steps → StepShock) := {ω | W ω < Wprime}
  have hS : MeasurableSet S := measurableSet_Iio.preimage (m.measurable_terminalWealth hP x₀)
  have hg_nn : 0 ≤ᵐ[m.trajectoryMeasure.restrict S] (fun ω ↦ Wprime - W ω) := by
    filter_upwards [ae_restrict_mem hS] with ω hω; exact sub_nonneg.mpr (le_of_lt hω)
  have hμS_pos : 0 < m.trajectoryMeasure S := pos_iff_ne_zero.mpr fun h0 ↦
    hα0.ne' (by rw [← hprob, m.probShortfall_apply, Measure.real, h0, ENNReal.toReal_zero])
  have hpos : 0 < ∫ ω in S, (Wprime - W ω) ∂m.trajectoryMeasure :=
    (integral_pos_iff_support_of_nonneg_ae hg_nn ((integrable_const Wprime).integrableOn.sub
      (m.integrable_terminalWealth hP x₀).integrableOn)).mpr
      (hμS_pos.trans_le ((by rw [Measure.restrict_apply hS, inter_self] :
        m.trajectoryMeasure S = (m.trajectoryMeasure.restrict S) S) ▸
        measure_mono fun ω hω ↦ sub_ne_zero.mpr (ne_of_gt hω)))
  have hint_sub : ∫ ω in S, (Wprime - W ω) ∂m.trajectoryMeasure =
      α * Wprime - ∫ ω in S, W ω ∂m.trajectoryMeasure := by
    rw [integral_sub (integrableOn_const (by simp))
      (m.integrable_terminalWealth hP x₀).integrableOn, setIntegral_const, smul_eq_mul,
      show m.trajectoryMeasure.real S = α by simpa [S, W, m.probShortfall_apply] using hprob]
  linarith

/-- Under `NullSingletonClass` and `0 < α < 1`, left-tail Expected Shortfall is strictly less than
left-tail Value-at-Risk: `m.expectedShortfallWealth x₀ α P < m.wealthValueAtRisk x₀ α P`. -/
theorem TwoFundMarket.expectedShortfallWealth_lt_wealthValueAtRisk
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.expectedShortfallWealth x₀ α P < m.wealthValueAtRisk x₀ α P := by
  have hprob := m.probShortfall_wealthValueAtRisk_eq hP x₀ hα0 hα1 hns
  have hcond := m.expectedShortfallWealth_eq_cond_tail_mean hP x₀ hα0 hα1 hprob hns
  have hmul := mul_lt_mul_of_pos_left
    (setIntegral_lt_mul_of_probShortfall_eq hP x₀ hα0 hprob) (inv_pos.mpr hα0)
  rw [← hcond.2, hcond.1]; rwa [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at hmul

/-- Under `NullSingletonClass` and `0 < α < 1`, left-tail Expected Shortfall is strictly less than
the expected terminal wealth `∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure`. -/
theorem TwoFundMarket.expectedShortfallWealth_lt_integral_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.expectedShortfallWealth x₀ α P <
      ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  let W := m.terminalWealth P x₀
  let Wstar := m.wealthValueAtRisk x₀ α P
  let S : Set (Fin m.steps → StepShock) := {ω | W ω < Wstar}
  have hS : MeasurableSet S := measurableSet_Iio.preimage (m.measurable_terminalWealth hP x₀)
  have hprob := m.probShortfall_wealthValueAtRisk_eq hP x₀ hα0 hα1 hns
  have hcond := m.expectedShortfallWealth_eq_cond_tail_mean hP x₀ hα0 hα1 hprob hns
  have hlt1 := setIntegral_lt_mul_of_probShortfall_eq hP x₀ hα0 hprob
  have hrealSc : m.trajectoryMeasure.real Sᶜ = 1 - α := by
    rw [probReal_compl_eq_one_sub hS, show m.trajectoryMeasure.real S = α by
      simpa [S, W, Wstar, m.probShortfall_apply] using hprob]
  have hle2 : (1 - α) * Wstar ≤ ∫ ω in Sᶜ, W ω ∂m.trajectoryMeasure := by
    rw [show (1 - α) * Wstar = ∫ _ω in Sᶜ, Wstar ∂m.trajectoryMeasure by
      rw [setIntegral_const, smul_eq_mul, hrealSc]]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (m.integrable_terminalWealth hP x₀).integrableOn hS.compl fun ω hω ↦ not_lt.mp hω
  have hmul : ∫ ω in S, W ω ∂m.trajectoryMeasure <
      α * ((∫ ω in S, W ω ∂m.trajectoryMeasure) + ∫ ω in Sᶜ, W ω ∂m.trajectoryMeasure) := by
    nlinarith [mul_lt_mul_of_pos_left hlt1 (sub_pos.mpr hα1),
      mul_le_mul_of_nonneg_left hle2 hα0.le]
  have hdiv := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hα0)
  rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul,
    integral_add_compl hS (m.integrable_terminalWealth hP x₀)] at hdiv
  rwa [← hcond.2, hcond.1]

/-! ### `\eqref{EW_ES_0}` literal inner-supremum analysis and repair -/

private theorem isGreatest_pointwise_rockafellar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) :
    IsGreatest (Set.range fun Wprime : ℝ ↦ Wprime + α⁻¹ * min (w - Wprime) 0) w := by
  refine ⟨⟨w, by simp⟩, ?_⟩
  rintro _ ⟨Wprime, rfl⟩; dsimp only
  rcases le_or_gt Wprime w with h | h
  · rw [min_eq_right (sub_nonneg.mpr h), mul_zero, add_zero]; exact h
  · rw [min_eq_left (sub_nonpos.mpr h.le)]
    have hinv : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
    nlinarith

/-- Evaluating `\sup_{W'}` pointwise inside the expectation in `\eqref{EW_ES_0}` collapses
`ewEsLiteralInnerSupObjective` to `expectedWithdrawals + (κ + ε) * ∫ W_T`, independent of `α`. -/
theorem TwoFundMarket.ewEsLiteralInnerSupObjective_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (κ : ℝ) :
    m.ewEsLiteralInnerSupObjective x₀ ε α κ P =
      m.expectedWithdrawals x₀ P +
        (κ + ε) * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  rw [m.ewEsLiteralInnerSupObjective_apply, show (fun ω ↦ m.totalWithdrawals P x₀ ω +
      κ * sSup (Set.range fun Wprime : ℝ ↦
        Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
      ε * m.terminalWealth P x₀ ω) =
      fun ω ↦ m.totalWithdrawals P x₀ ω + (κ + ε) * m.terminalWealth P x₀ ω from
      funext fun ω ↦ by
        rw [(isGreatest_pointwise_rockafellar hα0 hα1 (m.terminalWealth P x₀ ω)).csSup_eq]; ring,
    integral_add (m.integrable_totalWithdrawals hP x₀)
      ((m.integrable_terminalWealth hP x₀).const_mul (κ + ε)),
    integral_const_mul, ← m.expectedWithdrawals_apply]

/-- The intended outer-supremum `EW-ES` objective (`\eqref{EW_ES_1}`) is always at most the
literal inner-supremum expression (`\eqref{EW_ES_0}`) for `0 < α < 1` and `0 ≤ κ`. -/
theorem TwoFundMarket.ewEsObjective_le_ewEsLiteralInnerSupObjective
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) :
    m.ewEsObjective x₀ ε α κ P ≤ m.ewEsLiteralInnerSupObjective x₀ ε α κ P := by
  have := isProb_map_neg_terminalWealth hP x₀
  have hmean := integral_le_expectedShortfall (integrable_id_map_neg_terminalWealth hP x₀)
    ⟨(sub_pos.mpr hα1).le, sub_lt_self 1 hα0⟩
  have hmeas : Measurable (fun ω ↦ -m.terminalWealth P x₀ ω) :=
    (m.measurable_terminalWealth hP x₀).neg
  rw [integral_map hmeas.aemeasurable aestronglyMeasurable_id (f := fun x : ℝ ↦ x),
    integral_neg] at hmean
  have hes_le : m.expectedShortfallWealth x₀ α P ≤
      ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
    rw [m.expectedShortfallWealth_apply, rvExpectedShortfall_apply]; linarith
  rw [m.ewEsObjective_eq hP x₀ ε hα0 hα1 hκ, m.ewEsLiteralInnerSupObjective_eq hP x₀ ε hα0 hα1 κ]
  nlinarith [mul_le_mul_of_nonneg_left hes_le hκ]

/-- Whenever `m.expectedShortfallWealth x₀ α P < ∫ W_T` and `0 < κ`, the outer-supremum
`EW-ES` objective (`\eqref{EW_ES_1}`) is strictly smaller than the literal inner-supremum
expression (`\eqref{EW_ES_0}`). -/
theorem TwoFundMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective_of_lt
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hlt : m.expectedShortfallWealth x₀ α P <
      ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure) :
    m.ewEsObjective x₀ ε α κ P < m.ewEsLiteralInnerSupObjective x₀ ε α κ P := by
  rw [m.ewEsObjective_eq hP x₀ ε hα0 hα1 hκ.le,
    m.ewEsLiteralInnerSupObjective_eq hP x₀ ε hα0 hα1 κ]
  linarith [mul_lt_mul_of_pos_left hlt hκ]

/-- Under `NullSingletonClass` of the terminal-wealth distribution, `0 < α < 1`, and `0 < κ`, the
outer-supremum `EW-ES` objective (`\eqref{EW_ES_1}`) is strictly smaller than the literal
inner-supremum expression (`\eqref{EW_ES_0}`). -/
theorem TwoFundMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.ewEsObjective x₀ ε α κ P < m.ewEsLiteralInnerSupObjective x₀ ε α κ P :=
  m.ewEsObjective_lt_ewEsLiteralInnerSupObjective_of_lt hP x₀ ε hα0 hα1 hκ
    (m.expectedShortfallWealth_lt_integral_terminalWealth hP x₀ hα0 hα1 hns)

/-! ### Outer interchange, Proposition `\label{prop_time}`, Corollary `\label{corollary_1}`, and
Pareto efficiency -/

/-- Any threshold slice `m.ewEsAuxObjective x₀ ε α κ Wprime P` is bounded above by the supremum
`m.ewEsObjective x₀ ε α κ P`. -/
theorem TwoFundMarket.ewEsAuxObjective_le_ewEsObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (Wprime : ℝ) {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    m.ewEsAuxObjective x₀ ε α κ Wprime P ≤ m.ewEsObjective x₀ ε α κ P := by
  rw [m.ewEsObjective_apply]
  exact le_csSup (m.bddAbove_range_ewEsAuxObjective hP x₀ ε hα0 hα1.le hκ) ⟨Wprime, rfl⟩

/-- Any admissible control's `EW-ES` objective is bounded above by the outer threshold value
function evaluated at `m.wealthValueAtRisk x₀ α P`. -/
theorem TwoFundMarket.ewEsObjective_le_ewEsOuterObjective_vaR
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε : ℝ) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) :
    m.ewEsObjective x₀ ε α κ P ≤ m.ewEsOuterObjective x₀ ε α κ (m.wealthValueAtRisk x₀ α P) := by
  rw [m.ewEsObjective_eq_ewEsAuxObjective_vaR hP x₀ ε hα0 hα1 hκ, m.ewEsOuterObjective_apply]
  exact le_csSup (m.bddAbove_image_ewEsAuxObjective x₀ ε α κ _) ⟨P, hP, rfl⟩

/-- Forward equivalence: if `Pstar` solves `EW-ES_{t_0}(α, κ)` for
`(α, κ) ∈ esParamDomain`, then `Wstar = m.wealthValueAtRisk x₀ α Pstar` maximizes the outer
threshold objective `ewEsOuterObjective` and `Pstar` solves `EW-LS_{t_0}(Wstar, κ / α)`. -/
theorem TwoFundMarket.prop_time_i
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwEs x₀ ε α κ Pstar) :
    m.SolvesOuterVar x₀ ε α κ (m.wealthValueAtRisk x₀ α Pstar) ∧
      m.SolvesEwLs x₀ ε (m.wealthValueAtRisk x₀ α Pstar) (κ / α) Pstar := by
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, hκ⟩ := hακ
  rw [m.solvesEwEs_iff, isMaxOn_iff] at hP; obtain ⟨hP_adm, hP_max⟩ := hP
  let Wstar := m.wealthValueAtRisk x₀ α Pstar
  have hval : m.ewEsAuxObjective x₀ ε α κ Wstar Pstar = m.ewEsObjective x₀ ε α κ Pstar :=
    (m.ewEsObjective_eq_ewEsAuxObjective_vaR hP_adm x₀ ε hα0 hα1 hκ.le).symm
  have hle_all : ∀ (Wprime : ℝ) {Q : FeedbackControl m.steps}, Q ∈ m.admissibleControls →
      m.ewEsAuxObjective x₀ ε α κ Wprime Q ≤ m.ewEsObjective x₀ ε α κ Pstar := fun Wprime Q hQ ↦
    (m.ewEsAuxObjective_le_ewEsObjective x₀ ε hα0 hα1 hκ.le Wprime hQ).trans (hP_max Q hQ)
  refine ⟨?_, ?_⟩
  · rw [m.solvesOuterVar_iff, isMaxOn_iff]; intro Wprime _
    refine (?_ : m.ewEsOuterObjective x₀ ε α κ Wprime ≤ m.ewEsObjective x₀ ε α κ Pstar).trans
      (by rw [← hval, m.ewEsOuterObjective_apply]
          exact le_csSup (m.bddAbove_image_ewEsAuxObjective x₀ ε α κ Wstar) ⟨Pstar, hP_adm, rfl⟩)
    rw [m.ewEsOuterObjective_apply]
    exact csSup_le (m.admissibleControls_nonempty.image _)
      (by rintro _ ⟨Q, hQ, rfl⟩; exact hle_all _ hQ)
  · rw [m.solvesEwLs_iff, isMaxOn_iff]; refine ⟨hP_adm, fun Q hQ ↦ ?_⟩
    have haux := hle_all Wstar hQ
    rw [← hval, m.ewEsAuxObjective_eq_ewLsObjective_add hQ,
      m.ewEsAuxObjective_eq_ewLsObjective_add hP_adm] at haux
    linarith

/-- Forward equivalence under a unique outer threshold maximizer `Wstar`: `Pstar` solving
`EW-ES_{t_0}(α, κ)` forces `m.wealthValueAtRisk x₀ α Pstar = Wstar` and `SolvesEwLs` at
`(Wstar, κ / α)`. -/
theorem TwoFundMarket.prop_time_i_of_unique
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ Wstar : ℝ}
    (hακ : (α, κ) ∈ esParamDomain)
    (huniq : ∀ Wprime, m.SolvesOuterVar x₀ ε α κ Wprime → Wprime = Wstar)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwEs x₀ ε α κ Pstar) :
    m.wealthValueAtRisk x₀ α Pstar = Wstar ∧ m.SolvesEwLs x₀ ε Wstar (κ / α) Pstar := by
  obtain ⟨houter, hls⟩ := m.prop_time_i hακ hP
  have hweq : m.wealthValueAtRisk x₀ α Pstar = Wstar := huniq _ houter
  exact ⟨hweq, hweq ▸ hls⟩

/-- Optimal `EW-ES` shortfall probability and Expected Shortfall attainment
(`\eqref{PCEE_props_2}`) under `NullSingletonClass` when `Wstar` is the unique outer maximizer
of `\eqref{W_star_1}`. -/
theorem TwoFundMarket.probShortfall_of_solvesEwEs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ Wstar : ℝ}
    (hακ : (α, κ) ∈ esParamDomain)
    (huniq : ∀ Wprime, m.SolvesOuterVar x₀ ε α κ Wprime → Wprime = Wstar)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwEs x₀ ε α κ Pstar)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth Pstar x₀))) :
    m.probShortfall x₀ Wstar Pstar = α ∧
      Wstar + α⁻¹ * m.linearShortfall x₀ Wstar Pstar = m.expectedShortfallWealth x₀ α Pstar := by
  have hweq := (m.prop_time_i_of_unique hακ huniq hP).1
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, _⟩ := hακ
  rw [m.solvesEwEs_iff] at hP; rw [← hweq]
  exact ⟨m.probShortfall_wealthValueAtRisk_eq hP.1 x₀ hα0 hα1 hns,
    m.linearShortfall_rockafellar_at_vaR hP.1 x₀ hα0 hα1⟩

private theorem ewEsOuter_eq_and_isMaxOn_aux_of_solvesOuterVar_of_solvesEwLs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ Wstar : ℝ}
    (hW : m.SolvesOuterVar x₀ ε α κ Wstar)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwLs x₀ ε Wstar (κ / α) Pstar) :
    m.ewEsOuterObjective x₀ ε α κ Wstar = m.ewEsAuxObjective x₀ ε α κ Wstar Pstar ∧
      IsMaxOn (fun W' ↦ m.ewEsAuxObjective x₀ ε α κ W' Pstar) Set.univ Wstar := by
  rw [m.solvesEwLs_iff, isMaxOn_iff] at hP; obtain ⟨hP_adm, hP_max⟩ := hP
  rw [m.solvesOuterVar_iff, isMaxOn_iff] at hW
  have houter_eq : m.ewEsOuterObjective x₀ ε α κ Wstar =
      m.ewEsAuxObjective x₀ ε α κ Wstar Pstar := by
    rw [m.ewEsOuterObjective_apply]
    refine le_antisymm (csSup_le (m.admissibleControls_nonempty.image _) ?_)
      (le_csSup (m.bddAbove_image_ewEsAuxObjective x₀ ε α κ Wstar) ⟨Pstar, hP_adm, rfl⟩)
    rintro _ ⟨Q, hQ, rfl⟩
    rw [m.ewEsAuxObjective_eq_ewLsObjective_add hQ,
      m.ewEsAuxObjective_eq_ewLsObjective_add hP_adm]
    linarith [hP_max Q hQ]
  refine ⟨houter_eq, isMaxOn_iff.mpr fun W' _ ↦ ?_⟩
  exact (show m.ewEsAuxObjective x₀ ε α κ W' Pstar ≤ m.ewEsOuterObjective x₀ ε α κ W' by
      rw [m.ewEsOuterObjective_apply]
      exact le_csSup (m.bddAbove_image_ewEsAuxObjective x₀ ε α κ W') ⟨Pstar, hP_adm, rfl⟩).trans
    ((hW W' (mem_univ W')).trans_eq houter_eq)

/-- Optimal `EW-ES` shortfall probability and Expected Shortfall attainment
(`\eqref{PCEE_props_2}`) without uniqueness, for any joint pair `(Wstar, Pstar)` satisfying
`SolvesOuterVar` and `SolvesEwLs` at `κ / α`. -/
theorem TwoFundMarket.probShortfall_of_solvesOuterVar_of_solvesEwLs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ Wstar : ℝ}
    (hακ : (α, κ) ∈ esParamDomain) (hW : m.SolvesOuterVar x₀ ε α κ Wstar)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwLs x₀ ε Wstar (κ / α) Pstar)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth Pstar x₀))) :
    m.probShortfall x₀ Wstar Pstar = α ∧
      Wstar + α⁻¹ * m.linearShortfall x₀ Wstar Pstar = m.expectedShortfallWealth x₀ α Pstar := by
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, hκ⟩ := hακ
  have hmax_aux := (ewEsOuter_eq_and_isMaxOn_aux_of_solvesOuterVar_of_solvesEwLs hW hP).2
  rw [m.solvesEwLs_iff] at hP
  have hprob := m.probShortfall_eq_of_isMaxOn_ewEsAuxObjective hP.1 x₀ ε hα0 hκ hmax_aux hns
  exact ⟨hprob, (m.expectedShortfallWealth_eq_cond_tail_mean hP.1 x₀ hα0 hα1 hprob hns).2⟩

/-- Converse equivalence: for `(α, κ) ∈ esParamDomain`, if `Wstar`
maximizes the outer threshold problem `SolvesOuterVar` and `Pstar` solves `EW-LS_{t_0}(Wstar, κ /
α)`, then `Pstar` solves `EW-ES_{t_0}(α, κ)` and attains the common optimal objective value. -/
theorem TwoFundMarket.prop_time_ii
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ Wstar : ℝ}
    (hακ : (α, κ) ∈ esParamDomain) (hW : m.SolvesOuterVar x₀ ε α κ Wstar)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwLs x₀ ε Wstar (κ / α) Pstar) :
    m.SolvesEwEs x₀ ε α κ Pstar ∧
      m.ewEsObjective x₀ ε α κ Pstar = m.ewEsOuterObjective x₀ ε α κ Wstar := by
  have haux := ewEsOuter_eq_and_isMaxOn_aux_of_solvesOuterVar_of_solvesEwLs hW hP
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, hκ⟩ := hακ
  rw [m.solvesEwLs_iff] at hP; rw [m.solvesOuterVar_iff, isMaxOn_iff] at hW
  have hes_eq : m.ewEsObjective x₀ ε α κ Pstar = m.ewEsOuterObjective x₀ ε α κ Wstar := by
    rw [m.ewEsObjective_apply, haux.1]
    exact le_antisymm
      (csSup_le (Set.range_nonempty _) fun _ ⟨W', hW'⟩ ↦
        hW' ▸ isMaxOn_iff.mp haux.2 W' (mem_univ W'))
      (le_csSup (m.bddAbove_range_ewEsAuxObjective hP.1 x₀ ε hα0 hα1.le hκ.le) ⟨Wstar, rfl⟩)
  refine ⟨(m.solvesEwEs_iff x₀ ε α κ Pstar).mpr ⟨hP.1, isMaxOn_iff.mpr fun Q hQ ↦ ?_⟩, hes_eq⟩
  exact (m.ewEsObjective_le_ewEsOuterObjective_vaR hQ x₀ ε hα0 hα1 hκ.le).trans
    ((hW _ (mem_univ _)).trans_eq hes_eq.symm)

/-- Optimal control set inclusion: every optimal control for `EW-ES_{t_0}`
across `(α, κ) ∈ esParamDomain` is optimal for `EW-LS_{t_0}` for some `(Wbar, κHat) ∈
lsParamDomain`. -/
theorem TwoFundMarket.optimalEsControlSet_subset_optimalLsControlSet
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) :
    m.optimalEsControlSet x₀ ε ⊆ m.optimalLsControlSet x₀ ε := by
  intro P hP; rw [m.mem_optimalEsControlSet_iff] at hP; obtain ⟨⟨α, κ⟩, hακ, hsol⟩ := hP
  have hls := (m.prop_time_i hακ hsol).2
  rw [mem_esParamDomain_iff] at hακ; rw [m.mem_optimalLsControlSet_iff]
  exact ⟨(m.wealthValueAtRisk x₀ α P, κ / α),
    by rw [mem_lsParamDomain_iff]; exact div_pos hακ.2.2 hακ.1, hls⟩

/-- Under `AlphaStarWellDefined` and `NullSingletonClass`, any `EW-ES_{t_0}(α, κ)` solution
`Pstar` induces `(m.wealthValueAtRisk x₀ α Pstar, κ / α) ∈ m.restrictedLsDomain x₀ ε`. -/
theorem TwoFundMarket.mem_restrictedLsDomain_of_solvesEwEs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain)
    (hwd : m.AlphaStarWellDefined x₀ ε (κ / α))
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwEs x₀ ε α κ Pstar)
    (hns : NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth Pstar x₀))) :
    (m.wealthValueAtRisk x₀ α Pstar, κ / α) ∈ m.restrictedLsDomain x₀ ε := by
  have hls := (m.prop_time_i hακ hP).2
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, hκ⟩ := hακ; rw [m.solvesEwEs_iff] at hP
  have hopt : m.optimalShortfallProb x₀ ε (κ / α) (m.wealthValueAtRisk x₀ α Pstar) = α := by
    rw [m.optimalShortfallProb_eq_of_alphaStarWellDefined hwd hls,
      m.probShortfall_wealthValueAtRisk_eq hP.1 x₀ hα0 hα1 hns]
  rw [m.mem_restrictedLsDomain_iff]; exact ⟨by linarith, by linarith, div_pos hκ hα0⟩

/-- Under global `AlphaStarWellDefined` and `NullSingletonClass`, every optimal `EW-ES_{t_0}`
control belongs to `m.optimalRestrictedLsControlSet x₀ ε`. -/
theorem TwoFundMarket.optimalEsControlSet_subset_optimalRestrictedLsControlSet
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε : ℝ}
    (hwd : ∀ κHat : ℝ, 0 < κHat → m.AlphaStarWellDefined x₀ ε κHat)
    (hns : ∀ P ∈ m.admissibleControls,
      NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.optimalEsControlSet x₀ ε ⊆ m.optimalRestrictedLsControlSet x₀ ε := by
  intro P hP; rw [m.mem_optimalEsControlSet_iff] at hP; obtain ⟨⟨α, κ⟩, hακ, hsol⟩ := hP
  have hκHat : 0 < κ / α := by rw [mem_esParamDomain_iff] at hακ; exact div_pos hακ.2.2 hακ.1
  have hmem := m.mem_restrictedLsDomain_of_solvesEwEs hακ (hwd (κ / α) hκHat) hsol
    (hns P ((m.solvesEwEs_iff x₀ ε α κ P).mp hsol).1)
  rw [m.mem_optimalRestrictedLsControlSet_iff]
  exact ⟨(m.wealthValueAtRisk x₀ α P, κ / α), hmem, (m.prop_time_i hακ hsol).2⟩

/-- Pareto efficiency for `(EW, LS)`: any optimal control of `EW-LS_{t_0}(Wbar, κHat)` with
zero stabilization weight `ε = 0` and `0 < κHat` is Pareto undominated in `(EW, LS)` among
admissible controls. -/
theorem TwoFundMarket.pareto_undominated_of_solvesEwLs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {Wbar κHat : ℝ} (hκ : 0 < κHat)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwLs x₀ 0 Wbar κHat Pstar) :
    ¬ ∃ Q ∈ m.admissibleControls,
      m.expectedWithdrawals x₀ Pstar ≤ m.expectedWithdrawals x₀ Q ∧
      m.linearShortfall x₀ Wbar Pstar ≤ m.linearShortfall x₀ Wbar Q ∧
      (m.expectedWithdrawals x₀ Pstar < m.expectedWithdrawals x₀ Q ∨
        m.linearShortfall x₀ Wbar Pstar < m.linearShortfall x₀ Wbar Q) := by
  rw [m.solvesEwLs_iff, isMaxOn_iff] at hP; rintro ⟨Q, hQ, hew, hls, hstrict⟩
  have hle := hP.2 Q hQ
  rw [m.ewLsObjective_eq hQ, m.ewLsObjective_eq hP.1] at hle
  simp only [zero_mul, add_zero] at hle
  rcases hstrict with hlt | hlt <;> nlinarith

/-- Pareto efficiency for `(EW, ES)`: any optimal control of `EW-ES_{t_0}(α, κ)` with zero
stabilization weight `ε = 0` and `(α, κ) ∈ esParamDomain` is Pareto undominated in `(EW, ES)`
among admissible controls. -/
theorem TwoFundMarket.pareto_undominated_of_solvesEwEs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain)
    {Pstar : FeedbackControl m.steps} (hP : m.SolvesEwEs x₀ 0 α κ Pstar) :
    ¬ ∃ Q ∈ m.admissibleControls,
      m.expectedWithdrawals x₀ Pstar ≤ m.expectedWithdrawals x₀ Q ∧
      m.expectedShortfallWealth x₀ α Pstar ≤ m.expectedShortfallWealth x₀ α Q ∧
      (m.expectedWithdrawals x₀ Pstar < m.expectedWithdrawals x₀ Q ∨
        m.expectedShortfallWealth x₀ α Pstar < m.expectedShortfallWealth x₀ α Q) := by
  rw [mem_esParamDomain_iff] at hακ; obtain ⟨hα0, hα1, hκ⟩ := hακ
  rw [m.solvesEwEs_iff, isMaxOn_iff] at hP; rintro ⟨Q, hQ, hew, hes, hstrict⟩
  have hle := hP.2 Q hQ
  rw [m.ewEsObjective_eq hQ x₀ 0 hα0 hα1 hκ.le,
    m.ewEsObjective_eq hP.1 x₀ 0 hα0 hα1 hκ.le] at hle; simp only [zero_mul, add_zero] at hle
  rcases hstrict with hlt | hlt <;> nlinarith

end Papers.arxiv_2502_16364
