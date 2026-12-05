module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation

/-!
# Market Scenarios, Economic Plausibility, and Factor Correlations in Tramp Shipping

This module formalizes the stochastic market-scenario construction and correlation analysis from
Section 6.1 and Appendix A.1 of Hanyu Cheng, Liangqi Cheng, and Xiwen Bai, *Dynamic Carbon
Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market* (`arXiv:2511.14471v1`),
proved in Lean with standard axioms.

In stage **P-2** of the two-stage tramp shipping deployment problem, future uncertainty in fuel
prices, cargo demand, and freight rates is discretized into qualitative market directions
(`falling`, `stable`, `rising`, corresponding to scaling factors `4 / 5`, `1`, and `6 / 5`).
Economic pass-through and supply-demand rules filter the `3³ = 27` directional triples down to
exactly `13` economically plausible market scenarios equipped with uniform probability `1 / 13`.

## Main declarations

* `Papers.arxiv_2511_14471.MarketDirection`: qualitative direction of market change (`falling`,
  `stable`, `rising`), with multiplicative scaling factor
  `Papers.arxiv_2511_14471.MarketDirection.scaleFactor` equal to `4 / 5`, `1`, and `6 / 5`.
* `Papers.arxiv_2511_14471.IsEconomicallyPlausible`: directional plausibility predicate on
  `(fuel, demand, freight)` encoding cost pass-through and supply-demand co-movement, with
  decidability instance `Papers.arxiv_2511_14471.instDecidableIsEconomicallyPlausible`.
* `Papers.arxiv_2511_14471.scenarioDirections`, `Papers.arxiv_2511_14471.fuelDirection`,
  `Papers.arxiv_2511_14471.demandDirection`, `Papers.arxiv_2511_14471.freightDirection`: the 13
  generated market scenarios on `Fin 13` and their coordinate directional projections.
* `Papers.arxiv_2511_14471.scenarioDirections_injective`,
  `Papers.arxiv_2511_14471.isEconomicallyPlausible_scenarioDirections`,
  `Papers.arxiv_2511_14471.mem_range_scenarioDirections_iff`,
  `Papers.arxiv_2511_14471.scenarioEquivPlausible`,
  `Papers.arxiv_2511_14471.card_economicallyPlausible_eq_thirteen`: injectivity and exact
  completeness of the 13 generated scenarios with respect to
  `Papers.arxiv_2511_14471.IsEconomicallyPlausible`.
* `Papers.arxiv_2511_14471.fuelFactor`, `Papers.arxiv_2511_14471.demandFactor`,
  `Papers.arxiv_2511_14471.freightFactor`, `Papers.arxiv_2511_14471.scenarioFactors`:
  real-valued random scaling factors on `Fin 13`.
* `Papers.arxiv_2511_14471.scenarioProb`, `Papers.arxiv_2511_14471.scenarioMeasure`,
  `Papers.arxiv_2511_14471.instIsProbabilityMeasureScenarioMeasure`,
  `Papers.arxiv_2511_14471.integral_scenarioMeasure`: uniform scenario weights `1 / 13` and
  canonical uniform probability measure on `Fin 13`.
* `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_six_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_one`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_four_fifths` (and `demandFactor` /
  `freightFactor` counterparts): exact marginal discrete distribution `(5 / 13, 3 / 13, 5 / 13)`
  on `(6 / 5, 1, 4 / 5)` for all three market factors.
* `Papers.arxiv_2511_14471.integral_fuelFactor`, `Papers.arxiv_2511_14471.variance_fuelFactor`,
  `Papers.arxiv_2511_14471.covariance_fuelFactor_demandFactor`,
  `Papers.arxiv_2511_14471.covariance_fuelFactor_freightFactor`,
  `Papers.arxiv_2511_14471.covariance_demandFactor_freightFactor` (and counterparts): unit
  expectations, exact variances `2 / 65`, and exact pairwise covariances `-4 / 325` and `4 / 325`.
* `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_demandFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_freightFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_demandFactor`,
  `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_freightFactor`,
  `Papers.arxiv_2511_14471.pearsonCorr_demandFactor_freightFactor`,
  `Papers.arxiv_2511_14471.scenarioCorrelationMatrix`,
  `Papers.arxiv_2511_14471.scenarioCorrelationMatrix_eq`: exact Pearson correlation coefficients
  (`1`, `-2 / 5`, `2 / 5`) and the `3 × 3` factor correlation matrix.

## Source correspondence

Anchored to `Arxiv_Draft.tex` (`arXiv:2511.14471v1`):

* Section 6.1: `Papers.arxiv_2511_14471.MarketDirection`,
  `Papers.arxiv_2511_14471.MarketDirection.scaleFactor`.
* Section 6.1, Table 5:
  `Papers.arxiv_2511_14471.IsEconomicallyPlausible`,
  `Papers.arxiv_2511_14471.isEconomicallyPlausible_iff`,
  `Papers.arxiv_2511_14471.instDecidableIsEconomicallyPlausible`.
* Section 6.1, Table 6:
  `Papers.arxiv_2511_14471.scenarioDirections`, `Papers.arxiv_2511_14471.fuelDirection`,
  `Papers.arxiv_2511_14471.demandDirection`, `Papers.arxiv_2511_14471.freightDirection`,
  `Papers.arxiv_2511_14471.scenarioDirections_injective`,
  `Papers.arxiv_2511_14471.isEconomicallyPlausible_scenarioDirections`,
  `Papers.arxiv_2511_14471.mem_range_scenarioDirections_iff`,
  `Papers.arxiv_2511_14471.scenarioEquivPlausible`,
  `Papers.arxiv_2511_14471.card_economicallyPlausible_eq_thirteen`.
* Section 6.1, Table 8:
  `Papers.arxiv_2511_14471.scenarioProb`, `Papers.arxiv_2511_14471.scenarioMeasure`,
  `Papers.arxiv_2511_14471.instIsProbabilityMeasureScenarioMeasure`,
  `Papers.arxiv_2511_14471.integral_scenarioMeasure`.
* Appendix A.1:
  `Papers.arxiv_2511_14471.fuelFactor`, `Papers.arxiv_2511_14471.demandFactor`,
  `Papers.arxiv_2511_14471.freightFactor`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_six_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_one`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_fuelFactor_eq_four_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_demandFactor_eq_six_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_demandFactor_eq_one`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_demandFactor_eq_four_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_freightFactor_eq_six_fifths`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_freightFactor_eq_one`,
  `Papers.arxiv_2511_14471.scenarioMeasure_real_freightFactor_eq_four_fifths`,
  `Papers.arxiv_2511_14471.integral_fuelFactor`,
  `Papers.arxiv_2511_14471.integral_demandFactor`,
  `Papers.arxiv_2511_14471.integral_freightFactor`,
  `Papers.arxiv_2511_14471.variance_fuelFactor`,
  `Papers.arxiv_2511_14471.variance_demandFactor`,
  `Papers.arxiv_2511_14471.variance_freightFactor`.
* Appendix A.1, Table 11 / Table A1:
  `Papers.arxiv_2511_14471.covariance_fuelFactor_demandFactor`,
  `Papers.arxiv_2511_14471.covariance_fuelFactor_freightFactor`,
  `Papers.arxiv_2511_14471.covariance_demandFactor_freightFactor`,
  `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_demandFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_freightFactor_self`,
  `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_demandFactor`,
  `Papers.arxiv_2511_14471.pearsonCorr_fuelFactor_freightFactor`,
  `Papers.arxiv_2511_14471.pearsonCorr_demandFactor_freightFactor`,
  `Papers.arxiv_2511_14471.scenarioCorrelationMatrix`,
  `Papers.arxiv_2511_14471.scenarioCorrelationMatrix_eq`,
  `Papers.arxiv_2511_14471.not_isAssociated_fuelFactor_demandFactor`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory NNReal ENNReal

namespace Papers.arxiv_2511_14471

/-! ### 1. Qualitative Market Directions and Scaling Factors -/

/-- Qualitative direction of change for a tramp shipping market parameter in stage **P-2**:
decreasing (`↓`, `falling`), unchanged (`—`, `stable`), or increasing (`↑`, `rising`). -/
inductive MarketDirection : Type
  | /-- Decreasing market state (`↓`, scaled to `80%` of the baseline value). -/
    falling
  | /-- Unchanged market state (`—`, kept at `100%` of the baseline value). -/
    stable
  | /-- Increasing market state (`↑`, scaled to `120%` of the baseline value). -/
    rising
  deriving DecidableEq, Repr

/-- Enumeration of the three qualitative market directions. -/
instance instFintypeMarketDirection : Fintype MarketDirection where
  elems := {.falling, .stable, .rising}
  complete d := by cases d <;> simp

/-- There are exactly three qualitative market directions. -/
@[simp, grind =]
theorem card_marketDirection : Fintype.card MarketDirection = 3 := by
  decide

/-- Signed integer step (`-1`, `0`, `1`) encoding a qualitative market direction. -/
private def MarketDirection.step : MarketDirection → ℤ
  | .falling => -1
  | .stable => 0
  | .rising => 1

/-- Multiplicative scaling factor associated with a qualitative market direction in stage **P-2**:
`4 / 5` (`80%`) for `falling`, `1` (`100%`) for `stable`, and `6 / 5` (`120%`) for `rising`. -/
noncomputable def MarketDirection.scaleFactor : MarketDirection → ℝ
  | .falling => 4 / 5
  | .stable => 1
  | .rising => 6 / 5

/-- Definitional unfolding of `Papers.arxiv_2511_14471.MarketDirection.scaleFactor`. -/
theorem MarketDirection.scaleFactor_def (d : MarketDirection) :
    d.scaleFactor =
      match d with
      | .falling => 4 / 5
      | .stable => 1
      | .rising => 6 / 5 := by
  rfl

@[simp, grind =]
theorem MarketDirection.scaleFactor_falling :
    MarketDirection.falling.scaleFactor = 4 / 5 := by
  rfl

@[simp, grind =]
theorem MarketDirection.scaleFactor_stable :
    MarketDirection.stable.scaleFactor = 1 := by
  rfl

@[simp, grind =]
theorem MarketDirection.scaleFactor_rising :
    MarketDirection.rising.scaleFactor = 6 / 5 := by
  rfl

private lemma MarketDirection.scaleFactor_eq_one_add_step (d : MarketDirection) :
    d.scaleFactor = 1 + (d.step : ℝ) / 5 := by
  cases d <;> norm_num [MarketDirection.step]

/-- Every qualitative market direction has a strictly positive multiplicative scaling factor. -/
theorem MarketDirection.scaleFactor_pos (d : MarketDirection) :
    0 < d.scaleFactor := by
  cases d <;> norm_num

/-- Distinct qualitative market directions have distinct real scaling factors. -/
theorem MarketDirection.scaleFactor_injective :
    Function.Injective MarketDirection.scaleFactor := by
  intro d₁ d₂ h
  cases d₁ <;> cases d₂
  all_goals simp only [scaleFactor_falling, scaleFactor_stable, scaleFactor_rising] at h
  all_goals first | rfl | norm_num at h

/-! ### 2. Economic Plausibility Rules and the 13 Generated Scenarios -/

/-- Economic plausibility predicate on directional changes `(fuel, demand, freight)` (Section 6.1,
Table 5): when fuel price and market demand move in the same direction
(or one is unchanged while the other moves), cost pass-through and supply-demand dynamics force
freight rates to move in that common direction; when fuel price and market demand move in strictly
opposite directions, freight rates may move in any direction. -/
def IsEconomicallyPlausible (fuel demand freight : MarketDirection) : Prop :=
  match fuel, demand with
  | .stable, .stable => freight = .stable
  | .stable, .rising => freight = .rising
  | .stable, .falling => freight = .falling
  | .rising, .stable => freight = .rising
  | .rising, .rising => freight = .rising
  | .rising, .falling => True
  | .falling, .stable => freight = .falling
  | .falling, .rising => True
  | .falling, .falling => freight = .falling

/-- Definitional unfolding of `Papers.arxiv_2511_14471.IsEconomicallyPlausible`. -/
theorem isEconomicallyPlausible_def (fuel demand freight : MarketDirection) :
    IsEconomicallyPlausible fuel demand freight ↔
      match fuel, demand with
      | .stable, .stable => freight = .stable
      | .stable, .rising => freight = .rising
      | .stable, .falling => freight = .falling
      | .rising, .stable => freight = .rising
      | .rising, .rising => freight = .rising
      | .rising, .falling => True
      | .falling, .stable => freight = .falling
      | .falling, .rising => True
      | .falling, .falling => freight = .falling := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_stable_stable (freight : MarketDirection) :
    IsEconomicallyPlausible .stable .stable freight ↔ freight = .stable := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_stable_rising (freight : MarketDirection) :
    IsEconomicallyPlausible .stable .rising freight ↔ freight = .rising := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_stable_falling (freight : MarketDirection) :
    IsEconomicallyPlausible .stable .falling freight ↔ freight = .falling := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_rising_stable (freight : MarketDirection) :
    IsEconomicallyPlausible .rising .stable freight ↔ freight = .rising := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_rising_rising (freight : MarketDirection) :
    IsEconomicallyPlausible .rising .rising freight ↔ freight = .rising := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_rising_falling (freight : MarketDirection) :
    IsEconomicallyPlausible .rising .falling freight ↔ True := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_falling_stable (freight : MarketDirection) :
    IsEconomicallyPlausible .falling .stable freight ↔ freight = .falling := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_falling_rising (freight : MarketDirection) :
    IsEconomicallyPlausible .falling .rising freight ↔ True := by
  rfl

@[simp, grind =]
theorem isEconomicallyPlausible_falling_falling (freight : MarketDirection) :
    IsEconomicallyPlausible .falling .falling freight ↔ freight = .falling := by
  rfl

/-- Logical characterization of `Papers.arxiv_2511_14471.IsEconomicallyPlausible`: either fuel
price and market demand move in strictly opposite directions (`rising` vs. `falling`), or freight
rate matches the unique active market direction (`demand` when `fuel = stable`, and `fuel`
otherwise). -/
theorem isEconomicallyPlausible_iff {fuel demand freight : MarketDirection} :
    IsEconomicallyPlausible fuel demand freight ↔
      (fuel = .rising ∧ demand = .falling) ∨
      (fuel = .falling ∧ demand = .rising) ∨
      (fuel = .stable ∧ freight = demand) ∨
      (fuel ≠ .stable ∧ demand ≠ .rising ∧ fuel = .rising ∧ freight = .rising) ∨
      (fuel = .rising ∧ demand = .rising ∧ freight = .rising) ∨
      (fuel = .falling ∧ demand ≠ .rising ∧ freight = .falling) := by
  cases fuel <;> cases demand <;> cases freight <;> simp

/-- Decidability of `Papers.arxiv_2511_14471.IsEconomicallyPlausible`. -/
instance instDecidableIsEconomicallyPlausible (fuel demand freight : MarketDirection) :
    Decidable (IsEconomicallyPlausible fuel demand freight) :=
  match fuel, demand with
  | .stable, .stable =>
      decidable_of_iff (freight = .stable)
        (isEconomicallyPlausible_stable_stable freight).symm
  | .stable, .rising =>
      decidable_of_iff (freight = .rising)
        (isEconomicallyPlausible_stable_rising freight).symm
  | .stable, .falling =>
      decidable_of_iff (freight = .falling)
        (isEconomicallyPlausible_stable_falling freight).symm
  | .rising, .stable =>
      decidable_of_iff (freight = .rising)
        (isEconomicallyPlausible_rising_stable freight).symm
  | .rising, .rising =>
      decidable_of_iff (freight = .rising)
        (isEconomicallyPlausible_rising_rising freight).symm
  | .rising, .falling =>
      decidable_of_iff True (isEconomicallyPlausible_rising_falling freight).symm
  | .falling, .stable =>
      decidable_of_iff (freight = .falling)
        (isEconomicallyPlausible_falling_stable freight).symm
  | .falling, .rising =>
      decidable_of_iff True (isEconomicallyPlausible_falling_rising freight).symm
  | .falling, .falling =>
      decidable_of_iff (freight = .falling)
        (isEconomicallyPlausible_falling_falling freight).symm

/-- The 13 generated market scenarios `(fuel, demand, freight)` indexed by `Fin 13` (Section 6.1,
Table 6, Scenarios 1 through 13 in stage **P-2**). -/
def scenarioDirections : Fin 13 → MarketDirection × MarketDirection × MarketDirection :=
  ![(.stable, .stable, .stable),
    (.stable, .rising, .rising),
    (.stable, .falling, .falling),
    (.rising, .stable, .rising),
    (.rising, .rising, .rising),
    (.rising, .falling, .stable),
    (.rising, .falling, .rising),
    (.rising, .falling, .falling),
    (.falling, .stable, .falling),
    (.falling, .rising, .stable),
    (.falling, .rising, .rising),
    (.falling, .rising, .falling),
    (.falling, .falling, .falling)]

/-- Definitional unfolding of `Papers.arxiv_2511_14471.scenarioDirections`. -/
theorem scenarioDirections_def :
    scenarioDirections =
      ![(.stable, .stable, .stable),
        (.stable, .rising, .rising),
        (.stable, .falling, .falling),
        (.rising, .stable, .rising),
        (.rising, .rising, .rising),
        (.rising, .falling, .stable),
        (.rising, .falling, .rising),
        (.rising, .falling, .falling),
        (.falling, .stable, .falling),
        (.falling, .rising, .stable),
        (.falling, .rising, .rising),
        (.falling, .rising, .falling),
        (.falling, .falling, .falling)] := by
  rfl

/-- Qualitative fuel-price direction in scenario `s : Fin 13`. -/
def fuelDirection (s : Fin 13) : MarketDirection :=
  (scenarioDirections s).1

/-- Definitional unfolding of `Papers.arxiv_2511_14471.fuelDirection`. -/
theorem fuelDirection_def (s : Fin 13) :
    fuelDirection s = (scenarioDirections s).1 := by
  rfl

/-- Qualitative market-demand direction in scenario `s : Fin 13`. -/
def demandDirection (s : Fin 13) : MarketDirection :=
  (scenarioDirections s).2.1

/-- Definitional unfolding of `Papers.arxiv_2511_14471.demandDirection`. -/
theorem demandDirection_def (s : Fin 13) :
    demandDirection s = (scenarioDirections s).2.1 := by
  rfl

/-- Qualitative freight-rate direction in scenario `s : Fin 13`. -/
def freightDirection (s : Fin 13) : MarketDirection :=
  (scenarioDirections s).2.2

/-- Definitional unfolding of `Papers.arxiv_2511_14471.freightDirection`. -/
theorem freightDirection_def (s : Fin 13) :
    freightDirection s = (scenarioDirections s).2.2 := by
  rfl

@[simp, grind =]
theorem prod_mk_directions (s : Fin 13) :
    (fuelDirection s, demandDirection s, freightDirection s) = scenarioDirections s := by
  rfl

/-- The 13 generated scenario triples are pairwise distinct. -/
theorem scenarioDirections_injective :
    Function.Injective scenarioDirections := by
  decide

/-- Every generated scenario in `Fin 13` satisfies the economic plausibility rules. -/
theorem isEconomicallyPlausible_scenarioDirections (s : Fin 13) :
    IsEconomicallyPlausible (fuelDirection s) (demandDirection s) (freightDirection s) := by
  revert s
  decide

/-- A directional triple `(fuel, demand, freight)` occurs among the 13 generated scenarios if and
only if it satisfies `Papers.arxiv_2511_14471.IsEconomicallyPlausible`. -/
theorem mem_range_scenarioDirections_iff
    {t : MarketDirection × MarketDirection × MarketDirection} :
    t ∈ Set.range scenarioDirections ↔ IsEconomicallyPlausible t.1 t.2.1 t.2.2 := by
  rcases t with ⟨d₁, d₂, d₃⟩
  simp only [Set.mem_range]
  revert d₁ d₂ d₃
  decide

/-- Canonical equivalence between the scenario index type `Fin 13` and the subtype of economically
plausible directional triples. -/
noncomputable def scenarioEquivPlausible :
    Fin 13 ≃ {t : MarketDirection × MarketDirection × MarketDirection //
      IsEconomicallyPlausible t.1 t.2.1 t.2.2} :=
  Equiv.ofBijective
    (fun s ↦ ⟨scenarioDirections s, isEconomicallyPlausible_scenarioDirections s⟩)
    ⟨fun _ _ h ↦ scenarioDirections_injective (Subtype.ext_iff.mp h),
      fun x ↦
        let ⟨s, hs⟩ := mem_range_scenarioDirections_iff.mpr x.2
        ⟨s, Subtype.ext hs⟩⟩

@[simp, grind =]
theorem coe_scenarioEquivPlausible (s : Fin 13) :
    (scenarioEquivPlausible s : MarketDirection × MarketDirection × MarketDirection) =
      scenarioDirections s := by
  rfl

/-- Exactly 13 of the `3³ = 27` directional triples are economically plausible. -/
theorem card_economicallyPlausible_eq_thirteen :
    Fintype.card {t : MarketDirection × MarketDirection × MarketDirection //
      IsEconomicallyPlausible t.1 t.2.1 t.2.2} = 13 := by
  simpa using (Fintype.card_congr scenarioEquivPlausible).symm

/-! ### 3. Random Scaling Factors and the Uniform Scenario Measure -/

noncomputable section

/-- Multiplicative fuel-price scaling factor in scenario `s : Fin 13`. -/
def fuelFactor (s : Fin 13) : ℝ :=
  (fuelDirection s).scaleFactor

/-- Definitional unfolding of `Papers.arxiv_2511_14471.fuelFactor`. -/
theorem fuelFactor_def (s : Fin 13) :
    fuelFactor s = (fuelDirection s).scaleFactor := by
  rfl

/-- Multiplicative market-demand scaling factor in scenario `s : Fin 13`. -/
def demandFactor (s : Fin 13) : ℝ :=
  (demandDirection s).scaleFactor

/-- Definitional unfolding of `Papers.arxiv_2511_14471.demandFactor`. -/
theorem demandFactor_def (s : Fin 13) :
    demandFactor s = (demandDirection s).scaleFactor := by
  rfl

/-- Multiplicative freight-rate scaling factor in scenario `s : Fin 13`. -/
def freightFactor (s : Fin 13) : ℝ :=
  (freightDirection s).scaleFactor

/-- Definitional unfolding of `Papers.arxiv_2511_14471.freightFactor`. -/
theorem freightFactor_def (s : Fin 13) :
    freightFactor s = (freightDirection s).scaleFactor := by
  rfl

/-- Fuel-price scaling factors are strictly positive in every scenario. -/
theorem fuelFactor_pos (s : Fin 13) : 0 < fuelFactor s :=
  (fuelDirection s).scaleFactor_pos

/-- Market-demand scaling factors are strictly positive in every scenario. -/
theorem demandFactor_pos (s : Fin 13) : 0 < demandFactor s :=
  (demandDirection s).scaleFactor_pos

/-- Freight-rate scaling factors are strictly positive in every scenario. -/
theorem freightFactor_pos (s : Fin 13) : 0 < freightFactor s :=
  (freightDirection s).scaleFactor_pos

/-- Uniform scenario probability weight `p_s = 1 / 13` on `Fin 13` (Section 6.1, Table 8). -/
def scenarioProb : Fin 13 → ℝ :=
  fun _ ↦ 1 / 13

/-- Definitional unfolding of `Papers.arxiv_2511_14471.scenarioProb`. -/
theorem scenarioProb_def :
    scenarioProb = fun _ : Fin 13 ↦ (1 / 13 : ℝ) := by
  rfl

@[simp, grind =]
theorem scenarioProb_apply (s : Fin 13) :
    scenarioProb s = 1 / 13 := by
  rfl

/-- Every scenario probability weight `p_s = 1 / 13` is strictly positive. -/
theorem scenarioProb_pos (s : Fin 13) :
    0 < scenarioProb s := by
  norm_num [scenarioProb]

/-- The uniform scenario probability weights sum to `1` across `Fin 13`. -/
theorem sum_scenarioProb :
    ∑ s : Fin 13, scenarioProb s = 1 := by
  simp

/-- Canonical uniform probability measure on the 13 market scenarios `Fin 13`, assigning mass
`1 / 13` to each scenario. -/
def scenarioMeasure : Measure (Fin 13) :=
  (1 / 13 : ℝ≥0) • Measure.count

/-- Definitional unfolding of `Papers.arxiv_2511_14471.scenarioMeasure`. -/
theorem scenarioMeasure_def :
    scenarioMeasure = (1 / 13 : ℝ≥0) • Measure.count := by
  rfl

/-- `Papers.arxiv_2511_14471.scenarioMeasure` is a probability measure on `Fin 13`. -/
instance instIsProbabilityMeasureScenarioMeasure :
    IsProbabilityMeasure scenarioMeasure where
  measure_univ := by
    rw [scenarioMeasure, smul_apply, Measure.count_univ]
    simp only [ENNReal.smul_def, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Decomposition of `Papers.arxiv_2511_14471.scenarioMeasure` as a uniform sum of Dirac point
masses over `Fin 13`. -/
theorem scenarioMeasure_eq_sum_dirac :
    scenarioMeasure = ∑ s : Fin 13, (1 / 13 : ℝ≥0∞) • Measure.dirac s := by
  rw [scenarioMeasure, Measure.count, Measure.sum_fintype]
  change ((1 / 13 : ℝ≥0) : ℝ≥0∞) • ∑ s : Fin 13, Measure.dirac s = _
  rw [Finset.smul_sum]
  norm_num

/-- Bochner integration with respect to `Papers.arxiv_2511_14471.scenarioMeasure` equals the
finite expectation weighted by `Papers.arxiv_2511_14471.scenarioProb`. -/
theorem integral_scenarioMeasure (g : Fin 13 → ℝ) :
    ∫ s, g s ∂scenarioMeasure = ∑ s : Fin 13, scenarioProb s * g s := by
  rw [scenarioMeasure, integral_smul_nnreal_measure, integral_count, NNReal.smul_def,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  norm_num [scenarioProb]

/-- Real measure of any singleton scenario `{s}` under `Papers.arxiv_2511_14471.scenarioMeasure`.
-/
@[simp, grind =]
theorem scenarioMeasure_real_singleton (s : Fin 13) :
    scenarioMeasure.real {s} = 1 / 13 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_scenarioMeasure]
  simp [Set.indicator]

/-! ### 4. Exact Marginal Distributions -/

private lemma scenarioMeasure_real_scaleFactor_eq (dir : Fin 13 → MarketDirection)
    (d : MarketDirection) :
    scenarioMeasure.real {s | (dir s).scaleFactor = d.scaleFactor} =
      ((Finset.univ.filter fun s : Fin 13 ↦ dir s = d).card : ℝ) / 13 := by
  let S : Finset (Fin 13) := Finset.univ.filter fun s : Fin 13 ↦ dir s = d
  have hset : {s : Fin 13 | (dir s).scaleFactor = d.scaleFactor} = (S : Set (Fin 13)) := by
    ext s
    simp [S, MarketDirection.scaleFactor_injective.eq_iff]
  rw [hset, ← integral_indicator_one MeasurableSet.of_discrete, integral_scenarioMeasure]
  have hsum : (∑ s : Fin 13, scenarioProb s * (S : Set (Fin 13)).indicator 1 s) =
      ∑ _s ∈ S, (1 / 13 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [Set.indicator, hs]
    · intro s _ hs
      simp [Set.indicator, hs]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Marginal probability `ℙ(fuelFactor = 6 / 5) = 5 / 13` (rising fuel prices). -/
theorem scenarioMeasure_real_fuelFactor_eq_six_fifths :
    scenarioMeasure.real {s | fuelFactor s = 6 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq fuelDirection .rising
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ fuelDirection s = .rising).card = 5 := by
    decide
  rw [hcard] at h
  simpa [fuelFactor] using h

/-- Marginal probability `ℙ(fuelFactor = 1) = 3 / 13` (unchanged fuel prices). -/
theorem scenarioMeasure_real_fuelFactor_eq_one :
    scenarioMeasure.real {s | fuelFactor s = 1} = 3 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq fuelDirection .stable
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ fuelDirection s = .stable).card = 3 := by
    decide
  rw [hcard] at h
  simpa [fuelFactor] using h

/-- Marginal probability `ℙ(fuelFactor = 4 / 5) = 5 / 13` (falling fuel prices). -/
theorem scenarioMeasure_real_fuelFactor_eq_four_fifths :
    scenarioMeasure.real {s | fuelFactor s = 4 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq fuelDirection .falling
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ fuelDirection s = .falling).card = 5 := by
    decide
  rw [hcard] at h
  simpa [fuelFactor] using h

/-- Marginal probability `ℙ(demandFactor = 6 / 5) = 5 / 13` (rising market demand). -/
theorem scenarioMeasure_real_demandFactor_eq_six_fifths :
    scenarioMeasure.real {s | demandFactor s = 6 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq demandDirection .rising
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ demandDirection s = .rising).card = 5 := by
    decide
  rw [hcard] at h
  simpa [demandFactor] using h

/-- Marginal probability `ℙ(demandFactor = 1) = 3 / 13` (unchanged market demand). -/
theorem scenarioMeasure_real_demandFactor_eq_one :
    scenarioMeasure.real {s | demandFactor s = 1} = 3 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq demandDirection .stable
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ demandDirection s = .stable).card = 3 := by
    decide
  rw [hcard] at h
  simpa [demandFactor] using h

/-- Marginal probability `ℙ(demandFactor = 4 / 5) = 5 / 13` (falling market demand). -/
theorem scenarioMeasure_real_demandFactor_eq_four_fifths :
    scenarioMeasure.real {s | demandFactor s = 4 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq demandDirection .falling
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ demandDirection s = .falling).card = 5 := by
    decide
  rw [hcard] at h
  simpa [demandFactor] using h

/-- Marginal probability `ℙ(freightFactor = 6 / 5) = 5 / 13` (rising freight rates). -/
theorem scenarioMeasure_real_freightFactor_eq_six_fifths :
    scenarioMeasure.real {s | freightFactor s = 6 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq freightDirection .rising
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ freightDirection s = .rising).card = 5 := by
    decide
  rw [hcard] at h
  simpa [freightFactor] using h

/-- Marginal probability `ℙ(freightFactor = 1) = 3 / 13` (unchanged freight rates). -/
theorem scenarioMeasure_real_freightFactor_eq_one :
    scenarioMeasure.real {s | freightFactor s = 1} = 3 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq freightDirection .stable
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ freightDirection s = .stable).card = 3 := by
    decide
  rw [hcard] at h
  simpa [freightFactor] using h

/-- Marginal probability `ℙ(freightFactor = 4 / 5) = 5 / 13` (falling freight rates). -/
theorem scenarioMeasure_real_freightFactor_eq_four_fifths :
    scenarioMeasure.real {s | freightFactor s = 4 / 5} = 5 / 13 := by
  have h := scenarioMeasure_real_scaleFactor_eq freightDirection .falling
  have hcard : (Finset.univ.filter fun s : Fin 13 ↦ freightDirection s = .falling).card = 5 := by
    decide
  rw [hcard] at h
  simpa [freightFactor] using h

/-! ### 5. Exact Expectations, Variances, Covariances, and Correlation Matrix -/

private lemma integral_scaleFactor_eq_one_of_sum_step_zero (dir : Fin 13 → MarketDirection)
    (hsum : (∑ s : Fin 13, (dir s).step) = 0) :
    (∫ s, (dir s).scaleFactor ∂scenarioMeasure) = 1 := by
  rw [integral_scenarioMeasure]
  have hexpand : (∑ s : Fin 13, scenarioProb s * (dir s).scaleFactor) =
      1 + ((∑ s : Fin 13, (dir s).step : ℤ) : ℝ) / 65 := by
    simp only [scenarioProb_apply, MarketDirection.scaleFactor_eq_one_add_step]
    push_cast
    calc
      (∑ s : Fin 13, (1 / 13 : ℝ) * (1 + ((dir s).step : ℝ) / 5))
        = ∑ s : Fin 13, ((1 / 13 : ℝ) + ((dir s).step : ℝ) / 65) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (∑ _s : Fin 13, (1 / 13 : ℝ)) + ∑ s : Fin 13, ((dir s).step : ℝ) / 65 :=
          Finset.sum_add_distrib
      _ = 1 + (∑ s : Fin 13, ((dir s).step : ℝ)) / 65 := by
          rw [Finset.sum_div]
          norm_num
  rw [hexpand, hsum]
  norm_num

private lemma covariance_scaleFactor_eq_of_sum_step_zero (dir₁ dir₂ : Fin 13 → MarketDirection)
    (hsum₁ : (∑ s : Fin 13, (dir₁ s).step) = 0)
    (hsum₂ : (∑ s : Fin 13, (dir₂ s).step) = 0) :
    cov[fun s ↦ (dir₁ s).scaleFactor, fun s ↦ (dir₂ s).scaleFactor; scenarioMeasure] =
      ((∑ s : Fin 13, (dir₁ s).step * (dir₂ s).step : ℤ) : ℝ) / 325 := by
  rw [ProbabilityTheory.covariance,
    integral_scaleFactor_eq_one_of_sum_step_zero dir₁ hsum₁,
    integral_scaleFactor_eq_one_of_sum_step_zero dir₂ hsum₂,
    integral_scenarioMeasure]
  simp only [scenarioProb_apply, MarketDirection.scaleFactor_eq_one_add_step]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma variance_scaleFactor_eq_of_sum_step_zero (dir : Fin 13 → MarketDirection)
    (hsum : (∑ s : Fin 13, (dir s).step) = 0) :
    Var[fun s ↦ (dir s).scaleFactor; scenarioMeasure] =
      ((∑ s : Fin 13, (dir s).step * (dir s).step : ℤ) : ℝ) / 325 := by
  rw [← ProbabilityTheory.covariance_self Measurable.of_discrete.aemeasurable]
  exact covariance_scaleFactor_eq_of_sum_step_zero dir dir hsum hsum

/-- The fuel-price scaling factor has expectation `1` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
@[simp, grind =]
theorem integral_fuelFactor :
    ∫ s, fuelFactor s ∂scenarioMeasure = 1 :=
  integral_scaleFactor_eq_one_of_sum_step_zero fuelDirection (by decide)

/-- The market-demand scaling factor has expectation `1` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
@[simp, grind =]
theorem integral_demandFactor :
    ∫ s, demandFactor s ∂scenarioMeasure = 1 :=
  integral_scaleFactor_eq_one_of_sum_step_zero demandDirection (by decide)

/-- The freight-rate scaling factor has expectation `1` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
@[simp, grind =]
theorem integral_freightFactor :
    ∫ s, freightFactor s ∂scenarioMeasure = 1 :=
  integral_scaleFactor_eq_one_of_sum_step_zero freightDirection (by decide)

/-- Exact variance `Var[fuelFactor] = 2 / 65` under `Papers.arxiv_2511_14471.scenarioMeasure`. -/
@[simp, grind =]
theorem variance_fuelFactor :
    Var[fuelFactor; scenarioMeasure] = 2 / 65 := by
  have h := variance_scaleFactor_eq_of_sum_step_zero fuelDirection (by decide)
  have hsq : (∑ s : Fin 13, (fuelDirection s).step * (fuelDirection s).step) = 10 := by decide
  rw [hsq] at h
  norm_num [fuelFactor] at h ⊢
  exact h

/-- Exact variance `Var[demandFactor] = 2 / 65` under `Papers.arxiv_2511_14471.scenarioMeasure`.
-/
@[simp, grind =]
theorem variance_demandFactor :
    Var[demandFactor; scenarioMeasure] = 2 / 65 := by
  have h := variance_scaleFactor_eq_of_sum_step_zero demandDirection (by decide)
  have hsq : (∑ s : Fin 13, (demandDirection s).step * (demandDirection s).step) = 10 := by decide
  rw [hsq] at h
  norm_num [demandFactor] at h ⊢
  exact h

/-- Exact variance `Var[freightFactor] = 2 / 65` under `Papers.arxiv_2511_14471.scenarioMeasure`.
-/
@[simp, grind =]
theorem variance_freightFactor :
    Var[freightFactor; scenarioMeasure] = 2 / 65 := by
  have h := variance_scaleFactor_eq_of_sum_step_zero freightDirection (by decide)
  have hsq : (∑ s : Fin 13, (freightDirection s).step * (freightDirection s).step) = 10 := by
    decide
  rw [hsq] at h
  norm_num [freightFactor] at h ⊢
  exact h

/-- Exact covariance `cov[fuelFactor, demandFactor] = -4 / 325` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
theorem covariance_fuelFactor_demandFactor :
    cov[fuelFactor, demandFactor; scenarioMeasure] = -4 / 325 := by
  have h := covariance_scaleFactor_eq_of_sum_step_zero fuelDirection demandDirection
    (by decide) (by decide)
  have hprod : (∑ s : Fin 13, (fuelDirection s).step * (demandDirection s).step) = -4 := by decide
  rw [hprod] at h
  norm_num [fuelFactor, demandFactor] at h ⊢
  exact h

/-- Exact covariance `cov[fuelFactor, freightFactor] = 4 / 325` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
theorem covariance_fuelFactor_freightFactor :
    cov[fuelFactor, freightFactor; scenarioMeasure] = 4 / 325 := by
  have h := covariance_scaleFactor_eq_of_sum_step_zero fuelDirection freightDirection
    (by decide) (by decide)
  have hprod : (∑ s : Fin 13, (fuelDirection s).step * (freightDirection s).step) = 4 := by decide
  rw [hprod] at h
  norm_num [fuelFactor, freightFactor] at h ⊢
  exact h

/-- Exact covariance `cov[demandFactor, freightFactor] = 4 / 325` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
theorem covariance_demandFactor_freightFactor :
    cov[demandFactor, freightFactor; scenarioMeasure] = 4 / 325 := by
  have h := covariance_scaleFactor_eq_of_sum_step_zero demandDirection freightDirection
    (by decide) (by decide)
  have hprod : (∑ s : Fin 13, (demandDirection s).step * (freightDirection s).step) = 4 := by
    decide
  rw [hprod] at h
  norm_num [demandFactor, freightFactor] at h ⊢
  exact h

/-- Self-correlation of `Papers.arxiv_2511_14471.fuelFactor` is `1`. -/
@[simp, grind =]
theorem pearsonCorr_fuelFactor_self :
    ProbabilityTheory.pearsonCorr fuelFactor fuelFactor scenarioMeasure = 1 :=
  ProbabilityTheory.pearsonCorr_self MemLp.of_discrete (by rw [variance_fuelFactor]; norm_num)

/-- Self-correlation of `Papers.arxiv_2511_14471.demandFactor` is `1`. -/
@[simp, grind =]
theorem pearsonCorr_demandFactor_self :
    ProbabilityTheory.pearsonCorr demandFactor demandFactor scenarioMeasure = 1 :=
  ProbabilityTheory.pearsonCorr_self MemLp.of_discrete (by rw [variance_demandFactor]; norm_num)

/-- Self-correlation of `Papers.arxiv_2511_14471.freightFactor` is `1`. -/
@[simp, grind =]
theorem pearsonCorr_freightFactor_self :
    ProbabilityTheory.pearsonCorr freightFactor freightFactor scenarioMeasure = 1 :=
  ProbabilityTheory.pearsonCorr_self MemLp.of_discrete (by rw [variance_freightFactor]; norm_num)

/-- Pearson correlation between `Papers.arxiv_2511_14471.fuelFactor` and
`Papers.arxiv_2511_14471.demandFactor` is `-2 / 5` (`-0.4`), capturing cost-driven demand
reduction (Appendix A.1, Table 11 / Table A1). -/
theorem pearsonCorr_fuelFactor_demandFactor :
    ProbabilityTheory.pearsonCorr fuelFactor demandFactor scenarioMeasure = -2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_def, covariance_fuelFactor_demandFactor,
    variance_fuelFactor, variance_demandFactor, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Symmetric Pearson correlation between `Papers.arxiv_2511_14471.demandFactor` and
`Papers.arxiv_2511_14471.fuelFactor` is `-2 / 5` (`-0.4`). -/
theorem pearsonCorr_demandFactor_fuelFactor :
    ProbabilityTheory.pearsonCorr demandFactor fuelFactor scenarioMeasure = -2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_comm, pearsonCorr_fuelFactor_demandFactor]

/-- Pearson correlation between `Papers.arxiv_2511_14471.fuelFactor` and
`Papers.arxiv_2511_14471.freightFactor` is `2 / 5` (`0.4`), capturing fuel-cost pass-through
to freight rates (Appendix A.1, Table 11 / Table A1). -/
theorem pearsonCorr_fuelFactor_freightFactor :
    ProbabilityTheory.pearsonCorr fuelFactor freightFactor scenarioMeasure = 2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_def, covariance_fuelFactor_freightFactor,
    variance_fuelFactor, variance_freightFactor, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Symmetric Pearson correlation between `Papers.arxiv_2511_14471.freightFactor` and
`Papers.arxiv_2511_14471.fuelFactor` is `2 / 5` (`0.4`). -/
theorem pearsonCorr_freightFactor_fuelFactor :
    ProbabilityTheory.pearsonCorr freightFactor fuelFactor scenarioMeasure = 2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_comm, pearsonCorr_fuelFactor_freightFactor]

/-- Pearson correlation between `Papers.arxiv_2511_14471.demandFactor` and
`Papers.arxiv_2511_14471.freightFactor` is `2 / 5` (`0.4`), capturing supply-demand freight
pricing (Appendix A.1, Table 11 / Table A1). -/
theorem pearsonCorr_demandFactor_freightFactor :
    ProbabilityTheory.pearsonCorr demandFactor freightFactor scenarioMeasure = 2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_def, covariance_demandFactor_freightFactor,
    variance_demandFactor, variance_freightFactor, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Symmetric Pearson correlation between `Papers.arxiv_2511_14471.freightFactor` and
`Papers.arxiv_2511_14471.demandFactor` is `2 / 5` (`0.4`). -/
theorem pearsonCorr_freightFactor_demandFactor :
    ProbabilityTheory.pearsonCorr freightFactor demandFactor scenarioMeasure = 2 / 5 := by
  rw [ProbabilityTheory.pearsonCorr_comm, pearsonCorr_demandFactor_freightFactor]

/-- Because fuel price and market demand have strictly negative covariance `-4 / 325`, the joint
pair `(fuelFactor, demandFactor)` is not positively associated under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
theorem not_isAssociated_fuelFactor_demandFactor :
    ¬ ProbabilityTheory.IsAssociated (fun s ↦ (fuelFactor s, demandFactor s)) scenarioMeasure := by
  intro hAssoc
  have hcov : 0 ≤ cov[fuelFactor, demandFactor; scenarioMeasure] :=
    hAssoc.covariance_comp_nonneg monotone_fst monotone_snd measurable_fst measurable_snd
      MemLp.of_discrete MemLp.of_discrete
  rw [covariance_fuelFactor_demandFactor] at hcov
  norm_num at hcov

/-- Indexed triple of random market scaling factors `![fuelFactor, demandFactor, freightFactor]`
ordered as `(fuel price, market demand, freight rate)`. -/
def scenarioFactors : Fin 3 → Fin 13 → ℝ :=
  ![fuelFactor, demandFactor, freightFactor]

/-- Definitional unfolding of `Papers.arxiv_2511_14471.scenarioFactors`. -/
theorem scenarioFactors_def :
    scenarioFactors = ![fuelFactor, demandFactor, freightFactor] := by
  rfl

@[simp, grind =]
theorem scenarioFactors_zero : scenarioFactors 0 = fuelFactor := by
  rfl

@[simp, grind =]
theorem scenarioFactors_one : scenarioFactors 1 = demandFactor := by
  rfl

@[simp, grind =]
theorem scenarioFactors_two : scenarioFactors 2 = freightFactor := by
  rfl

/-- The `3 × 3` Pearson correlation matrix of `![fuelFactor, demandFactor, freightFactor]` under
`Papers.arxiv_2511_14471.scenarioMeasure`. -/
def scenarioCorrelationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ProbabilityTheory.pearsonCorr (scenarioFactors i) (scenarioFactors j) scenarioMeasure

/-- Definitional unfolding of `Papers.arxiv_2511_14471.scenarioCorrelationMatrix`. -/
theorem scenarioCorrelationMatrix_def :
    scenarioCorrelationMatrix =
      Matrix.of fun i j ↦
        ProbabilityTheory.pearsonCorr (scenarioFactors i) (scenarioFactors j) scenarioMeasure := by
  rfl

@[simp, grind =]
theorem scenarioCorrelationMatrix_apply (i j : Fin 3) :
    scenarioCorrelationMatrix i j =
      ProbabilityTheory.pearsonCorr (scenarioFactors i) (scenarioFactors j) scenarioMeasure := by
  rfl

/-- The market-factor Pearson correlation matrix is symmetric. -/
theorem scenarioCorrelationMatrix_isSymm :
    scenarioCorrelationMatrix.IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, ProbabilityTheory.pearsonCorr_comm]

/-- Exact evaluation of the `3 × 3` Pearson correlation matrix (Appendix A.1, Table 11 / Table
A1) among fuel price, market demand, and freight rate: diagonal entries equal `1`,
fuel-demand correlation equals `-2 / 5` (`-0.4`), and both fuel-freight and demand-freight
correlations equal `2 / 5` (`0.4`). -/
theorem scenarioCorrelationMatrix_eq :
    scenarioCorrelationMatrix =
      Matrix.of ![![1, -2 / 5, 2 / 5], ![-2 / 5, 1, 2 / 5], ![2 / 5, 2 / 5, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pearsonCorr_fuelFactor_demandFactor, pearsonCorr_demandFactor_fuelFactor,
      pearsonCorr_fuelFactor_freightFactor, pearsonCorr_freightFactor_fuelFactor,
      pearsonCorr_demandFactor_freightFactor, pearsonCorr_freightFactor_demandFactor]

end

end Papers.arxiv_2511_14471

end

