module

/- Source paper attribution (adapted work):
   Adapted from: Wenqing Ai, Hanyu Cheng, and Wei Qi, "Optimizing Urban Electric Vehicle Charging
   and Battery Swapping Infrastructure: A Location-Inventory-Grid Model", arXiv:2511.14308 (v1),
   https://arxiv.org/abs/2511.14308v1 (submitted 2025-11-18),
   Transportation Research Part E 214 (2026), 104897, DOI: 10.1016/j.tre.2026.104897.
   Copyright (c) 2025 Wenqing Ai, Hanyu Cheng, and Wei Qi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or publisher is implied.
-/

public import Papers.arxiv_2511_14308.StationInventory
public import Papers.arxiv_2511_14308.RegulationMarket

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Infrastructure Cost Formulations, Spatial Integration, and Piecewise Regularity

This module formalizes Section 6 of Ai, Cheng, and Qi
(`arXiv:2511.14308v1`, lines 471–517): centralized and decentralized battery and cost densities,
their reduced `(ρ_c, Q)` formulations connected to the inventory and regulation-market bounds,
the regional spatial integral objective `J^{CA}` with pointwise minimization equivalence, and
piecewise `C^2` differentiability together with the exact derivative jump at the threshold
`Q = ν`.

## Main declarations

### Section 6: Battery and cost density formulations
* `Papers.arxiv_2511_14308.centralizedBatteryDensity`,
  `Papers.arxiv_2511_14308.decentralizedBatteryDensity`:
  battery stock densities `B = R + r + Q * ρ_s` and `B^B = r^B`.
* `Papers.arxiv_2511_14308.electricityCost`,
  `Papers.arxiv_2511_14308.scenarioWeightedDemand`,
  `Papers.arxiv_2511_14308.roundTripTransportCost`,
  `Papers.arxiv_2511_14308.regulationRevenue`:
  cost-density components and bridge `roundTripTransportCost_eq_two_mul_oneWayTransportCost`.
* `Papers.arxiv_2511_14308.centralizedCostDensity`,
  `Papers.arxiv_2511_14308.centralizedTotalCostDensity`,
  `Papers.arxiv_2511_14308.decentralizedCostDensity`: centralized and decentralized cost
  densities, with regulation-bid monotonicity and saturation optimality.
* `Papers.arxiv_2511_14308.reducedCentralizedBattery`,
  `Papers.arxiv_2511_14308.reducedCentralizedBatteryPaper`,
  `Papers.arxiv_2511_14308.reducedCentralizedBattery_sub_paper`,
  `Papers.arxiv_2511_14308.reducedCentralizedRegBidWithVar`,
  `Papers.arxiv_2511_14308.reducedCentralizedRegBid`,
  `Papers.arxiv_2511_14308.reducedCentralizedCostWithVar`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_eq_low_of_le`,
  `Papers.arxiv_2511_14308.reducedCentralizedCost_eq_high_of_gt`:
  reduced `(ρ_c, Q)` centralized formulations connecting directly to `StationInventory` and
  `RegulationMarket`.
* `Papers.arxiv_2511_14308.reducedDecentralizedBattery`,
  `Papers.arxiv_2511_14308.reducedDecentralizedCost`,
  `Papers.arxiv_2511_14308.decentralizedRegUpperBoundAggregate_eq_mul_spare`,
  `Papers.arxiv_2511_14308.reducedDecentralizedCostPerStation`:
  reduced aggregate and per-station decentralized battery and cost density formulations.

### Spatial integral objective and piecewise regularity
* `Papers.arxiv_2511_14308.totalInfraCost`, `Papers.arxiv_2511_14308.totalInfraCost_const`,
  `Papers.arxiv_2511_14308.totalInfraCost_diamondDistrict`,
  `Papers.arxiv_2511_14308.totalInfraCost_le_of_pointwise_le`,
  `Papers.arxiv_2511_14308.sInf_totalInfraCost_eq_integral_sInf`: spatial integral `J^{CA}` and
  pointwise minimization equivalence.
* `Papers.arxiv_2511_14308.contDiffAt_reducedCentralizedCostWithVar_low`,
  `Papers.arxiv_2511_14308.contDiffAt_reducedCentralizedCostWithVar_high`,
  `Papers.arxiv_2511_14308.contDiffAt_reducedCentralizedCostWithVar_low_noReg`,
  `Papers.arxiv_2511_14308.contDiffAt_reducedCentralizedCostWithVar_high_noReg`: `C^2`
  smoothness on each positivity branch (active-regulation and `p = 0` variants).
* `Papers.arxiv_2511_14308.phiStationLow`, `Papers.arxiv_2511_14308.phiStationHigh`,
  `Papers.arxiv_2511_14308.hasDerivAt_phiStationLow`,
  `Papers.arxiv_2511_14308.hasDerivAt_phiStationHigh`,
  `Papers.arxiv_2511_14308.hasDerivWithinAt_phiStation_Iic`,
  `Papers.arxiv_2511_14308.hasDerivWithinAt_phiStation_Ici`,
  `Papers.arxiv_2511_14308.phiStation_highDeriv_sub_lowDeriv_at_threshold`,
  `Papers.arxiv_2511_14308.not_differentiableAt_phiStation_at_threshold`: left/right derivative
  jump and corner non-differentiability at `Q = ν`.
* `Papers.arxiv_2511_14308.beijing_piecewiseRegularity_witness`: concrete Beijing baseline
  non-vacuity witness for high-`Q` `C^2` regularity and threshold corner non-differentiability.

## Source correspondence

* `main.tex` lines 476–495 (`\label{sec:cost_function}`, `\eqref{eqn:battery_density}`,
  `\eqref{eqn:C_density}`): centralized battery and cost density formulations.
* `main.tex` lines 497–504: spatial integral objective `J^{CA}`, pointwise equivalence, and
  piecewise `C^2` differentiability on each branch of `\eqref{eq:phi_Q}`.
* `main.tex` lines 506–517 (`\eqref{eqn:battery_density_bench}`, `\eqref{eqn:cost_density_bench}`):
  decentralized benchmark battery and cost density.

## Formalization notes

* Reduced centralized and decentralized inventory and regulation-capacity expressions inherit the
  aggregate-consistent `swappingReorderCorrected`, `decentralizedSpareCorrected`,
  `correctedInTransitVariance`, and `decentralizedRegUpperBoundAggregate` formulas established in
  `StationInventory` and `RegulationMarket` (`arXiv:2511.14308`);
  `reducedCentralizedBattery_sub_paper` records the exact `√ρ_s` discrepancy, while
  `reducedDecentralizedCostPerStation` pairs the per-station `decentralizedSparePaperRHS` and
  `decentralizedRegUpperBoundCorrected` formulas.
-/

public section

namespace Papers.arxiv_2511_14308

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped NNReal Topology

noncomputable section

/-! ### Section 6: Battery Density and Cost Density Formulations -/

/-- Battery density per unit area in the centralized charging paradigm `R + r + Q * ρ_s`. -/
def centralizedBatteryDensity (R r Q ρ_s : ℝ) : ℝ := R + r + Q * ρ_s

/-- Definitional expansion of `centralizedBatteryDensity`. -/
theorem centralizedBatteryDensity_def (R r Q ρ_s : ℝ) :
    centralizedBatteryDensity R r Q ρ_s = R + r + Q * ρ_s := by rfl

/-- Battery density per unit area in the decentralized charging paradigm `rB`. -/
def decentralizedBatteryDensity (rB : ℝ) : ℝ := rB

/-- Definitional expansion of `decentralizedBatteryDensity`. -/
theorem decentralizedBatteryDensity_def (rB : ℝ) :
    decentralizedBatteryDensity rB = rB := by rfl

/-- Total electricity charging cost per unit area across bidding periods `𝒵` and scenarios `𝒩`. -/
def electricityCost {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC : ℝ) : ℝ :=
  ∑ z : 𝒵, ∑ n : 𝒩, cE n * κ n * μbarZN z n * BC

/-- Definitional expansion of `electricityCost`. -/
theorem electricityCost_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC : ℝ) :
    electricityCost cE κ μbarZN BC = ∑ z : 𝒵, ∑ n : 𝒩, cE n * κ n * μbarZN z n * BC := by rfl

/-- Scenario-weighted swap demand aggregated across periods `𝒵` and scenarios `𝒩`. -/
def scenarioWeightedDemand {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) : ℝ :=
  ∑ z : 𝒵, ∑ n : 𝒩, κ n * μbarZN z n

/-- Definitional expansion of `scenarioWeightedDemand`. -/
theorem scenarioWeightedDemand_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) :
    scenarioWeightedDemand κ μbarZN = ∑ z : 𝒵, ∑ n : 𝒩, κ n * μbarZN z n := by rfl

/-- Round-trip battery transport cost per unit area at charging density `ρ_c` and reorder `Q`. -/
def roundTripTransportCost {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cT : ℝ) (κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (ρ_c Q : ℝ) : ℝ :=
  2 * √2 * cT / (3 * √ρ_c * Q) * scenarioWeightedDemand κ μbarZN

/-- Definitional expansion of `roundTripTransportCost`. -/
theorem roundTripTransportCost_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cT : ℝ) (κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (ρ_c Q : ℝ) :
    roundTripTransportCost cT κ μbarZN ρ_c Q =
      2 * √2 * cT / (3 * √ρ_c * Q) * scenarioWeightedDemand κ μbarZN := by rfl

/-- Expresses `roundTripTransportCost` in terms of `oneWayTransportCost`. -/
theorem roundTripTransportCost_eq_two_mul_oneWayTransportCost {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cT : ℝ) (κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (ρ_c Q : ℝ) :
    roundTripTransportCost cT κ μbarZN ρ_c Q =
      (2 * oneWayTransportCost cT ρ_c / Q) * scenarioWeightedDemand κ μbarZN := by
  rw [roundTripTransportCost_def, oneWayTransportCost_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Frequency regulation revenue `∑ z, p z * Bbar z` across bidding periods `𝒵`. -/
def regulationRevenue {𝒵 : Type*} [Fintype 𝒵] (p Bbar : 𝒵 → ℝ) : ℝ :=
  ∑ z : 𝒵, p z * Bbar z

/-- Definitional expansion of `regulationRevenue`. -/
theorem regulationRevenue_def {𝒵 : Type*} [Fintype 𝒵] (p Bbar : 𝒵 → ℝ) :
    regulationRevenue p Bbar = ∑ z : 𝒵, p z * Bbar z := by rfl

@[simp, grind =]
theorem regulationRevenue_zero_left {𝒵 : Type*} [Fintype 𝒵] (Bbar : 𝒵 → ℝ) :
    regulationRevenue (0 : 𝒵 → ℝ) Bbar = 0 := by
  simp [regulationRevenue_def]

@[simp, grind =]
theorem regulationRevenue_zero_right {𝒵 : Type*} [Fintype 𝒵] (p : 𝒵 → ℝ) :
    regulationRevenue p (0 : 𝒵 → ℝ) = 0 := by
  simp [regulationRevenue_def]

/-- Centralized cost density per unit area excluding fixed swapping-station depreciation. -/
def centralizedCostDensity {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT R r Q ρ_s ρ_c : ℝ)
    (p Bbar : 𝒵 → ℝ) : ℝ :=
  electricityCost cE κ μbarZN BC + cC * ρ_c + cBat * centralizedBatteryDensity R r Q ρ_s +
    roundTripTransportCost cT κ μbarZN ρ_c Q - regulationRevenue p Bbar

/-- Definitional expansion of `centralizedCostDensity`. -/
theorem centralizedCostDensity_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT R r Q ρ_s ρ_c : ℝ)
    (p Bbar : 𝒵 → ℝ) :
    centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar =
      electricityCost cE κ μbarZN BC + cC * ρ_c + cBat * centralizedBatteryDensity R r Q ρ_s +
        roundTripTransportCost cT κ μbarZN ρ_c Q - regulationRevenue p Bbar := by rfl

/-- Total centralized cost density including swapping-station depreciation `cS * ρ_s`. -/
def centralizedTotalCostDensity {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cS cC cBat cT R r Q ρ_s ρ_c : ℝ)
    (p Bbar : 𝒵 → ℝ) : ℝ :=
  centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar + cS * ρ_s

/-- Definitional expansion of `centralizedTotalCostDensity`. -/
theorem centralizedTotalCostDensity_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cS cC cBat cT R r Q ρ_s ρ_c : ℝ)
    (p Bbar : 𝒵 → ℝ) :
    centralizedTotalCostDensity cE κ μbarZN BC cS cC cBat cT R r Q ρ_s ρ_c p Bbar =
      centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar + cS * ρ_s := by rfl

/-- For nonnegative clearing prices `p`, `centralizedCostDensity` is antitone in the capacity
bids `Bbar`. -/
theorem centralizedCostDensity_antitone_regulationBid {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    {cE κ : 𝒩 → ℝ} {μbarZN : 𝒵 → 𝒩 → ℝ} {BC cC cBat cT R r Q ρ_s ρ_c : ℝ}
    {p Bbar₁ Bbar₂ : 𝒵 → ℝ} (hp : ∀ z, 0 ≤ p z) (hB : ∀ z, Bbar₁ z ≤ Bbar₂ z) :
    centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar₂ ≤
      centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar₁ := by
  simp only [centralizedCostDensity_def, regulationRevenue_def]
  have hsum : ∑ z : 𝒵, p z * Bbar₁ z ≤ ∑ z : 𝒵, p z * Bbar₂ z :=
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z) (hp z)
  linarith

/-- Minimizing `centralizedCostDensity` over bids bounded above by `BbarMax` saturates at
`BbarMax` when `∀ z, 0 ≤ p z`. -/
theorem centralizedCostDensity_isMinOn_regulationBid {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT R r Q ρ_s ρ_c : ℝ)
    {p BbarMax : 𝒵 → ℝ} (hp : ∀ z, 0 ≤ p z) :
    IsMinOn
      (fun Bbar ↦ centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar)
      { Bbar : 𝒵 → ℝ | ∀ z, Bbar z ≤ BbarMax z } BbarMax :=
  fun _ hB ↦ centralizedCostDensity_antitone_regulationBid hp hB

/-- When clearing prices are strictly positive (`∀ z, 0 < p z`), `BbarMax` is the unique
feasible bid attaining the minimum of `centralizedCostDensity` on
`{ Bbar | ∀ z, Bbar z ≤ BbarMax z }`. -/
theorem centralizedCostDensity_isMinOn_regulationBid_iff {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    {cE κ : 𝒩 → ℝ} {μbarZN : 𝒵 → 𝒩 → ℝ} {BC cC cBat cT R r Q ρ_s ρ_c : ℝ}
    {p BbarMax Bbar : 𝒵 → ℝ} (hp : ∀ z, 0 < p z) (hB : ∀ z, Bbar z ≤ BbarMax z) :
    centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar ≤
        centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p BbarMax ↔
      Bbar = BbarMax := by
  constructor
  · intro hle
    simp only [centralizedCostDensity_def, regulationRevenue_def] at hle
    have hdiff : ∑ z : 𝒵, p z * (BbarMax z - Bbar z) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun z _ ↦
        mul_nonneg (hp z).le (sub_nonneg.mpr (hB z)))
      have hsub : ∑ z : 𝒵, p z * (BbarMax z - Bbar z) =
          (∑ z : 𝒵, p z * BbarMax z) - ∑ z : 𝒵, p z * Bbar z := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (hp z).le (sub_nonneg.mpr (hB z))] at hdiff
    ext z
    rcases mul_eq_zero.mp (hdiff z (Finset.mem_univ z)) with hp0 | hsub0
    · exact absurd hp0 (hp z).ne'
    · linarith
  · rintro rfl
    exact le_rfl

/-- Benchmark decentralized cost density per unit area. -/
def decentralizedCostDensity {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat ρ_s rB : ℝ)
    (p BbarB : 𝒵 → ℝ) : ℝ :=
  electricityCost cE κ μbarZN BC + cI * ρ_s + cBat * decentralizedBatteryDensity rB -
    regulationRevenue p BbarB

/-- Definitional expansion of `decentralizedCostDensity`. -/
theorem decentralizedCostDensity_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat ρ_s rB : ℝ)
    (p BbarB : 𝒵 → ℝ) :
    decentralizedCostDensity cE κ μbarZN BC cI cBat ρ_s rB p BbarB =
      electricityCost cE κ μbarZN BC + cI * ρ_s + cBat * decentralizedBatteryDensity rB -
        regulationRevenue p BbarB := by rfl

/-- Reduced centralized battery density using `swappingReorderCorrected` and
`primaryStockLowerBound`. -/
def reducedCentralizedBattery (q TC ρ_s μbar σbar εC εS ρ_c Q : ℝ) : ℝ :=
  let Δ := roundTripPlusChargeTime q ρ_c TC
  let ν := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
  let φ := phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q
  let TT := oneWayTravelTime q ρ_c
  centralizedBatteryDensity (primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC)
    (swappingReorderCorrected TT μbar ρ_s σbar εS) Q ρ_s

/-- Definitional expansion of `reducedCentralizedBattery`. -/
theorem reducedCentralizedBattery_def (q TC ρ_s μbar σbar εC εS ρ_c Q : ℝ) :
    reducedCentralizedBattery q TC ρ_s μbar σbar εC εS ρ_c Q =
      centralizedBatteryDensity
        (primaryStockLowerBound q ρ_c TC μbar Q ρ_s
          (phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2)
            (phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) Q)
          εC)
        (swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS) Q ρ_s := by rfl

/-- Reduced centralized battery density using `swappingReorderPaperRHS`. -/
def reducedCentralizedBatteryPaper (q TC ρ_s μbar σbar εC εS ρ_c Q : ℝ) : ℝ :=
  let Δ := roundTripPlusChargeTime q ρ_c TC
  let ν := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
  let φ := phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q
  let TT := oneWayTravelTime q ρ_c
  centralizedBatteryDensity (primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC)
    (swappingReorderPaperRHS TT μbar ρ_s σbar εS) Q ρ_s

/-- Definitional expansion of `reducedCentralizedBatteryPaper`. -/
theorem reducedCentralizedBatteryPaper_def (q TC ρ_s μbar σbar εC εS ρ_c Q : ℝ) :
    reducedCentralizedBatteryPaper q TC ρ_s μbar σbar εC εS ρ_c Q =
      centralizedBatteryDensity
        (primaryStockLowerBound q ρ_c TC μbar Q ρ_s
          (phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2)
            (phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) Q)
          εC)
        (swappingReorderPaperRHS (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS) Q ρ_s := by rfl

/-- Exact discrepancy between `reducedCentralizedBattery` and `reducedCentralizedBatteryPaper` for
`0 ≤ q`. -/
theorem reducedCentralizedBattery_sub_paper {q : ℝ} (hq : 0 ≤ q)
    (TC ρ_s μbar σbar εC εS ρ_c Q : ℝ) :
    reducedCentralizedBattery q TC ρ_s μbar σbar εC εS ρ_c Q -
        reducedCentralizedBatteryPaper q TC ρ_s μbar σbar εC εS ρ_c Q =
      (gaussianReal 0 1).quantile (1 - εS) * √(oneWayTravelTime q ρ_c) * (1 - √ρ_s) * σbar := by
  rw [reducedCentralizedBattery_def, reducedCentralizedBatteryPaper_def,
    centralizedBatteryDensity_def, centralizedBatteryDensity_def]
  have hTT : 0 ≤ oneWayTravelTime q ρ_c := by rw [oneWayTravelTime_def]; positivity
  linarith [swappingReorderCorrected_sub_paperRHS (μbar := μbar) (ρ_s := ρ_s)
    (σbar := σbar) (εS := εS) hTT]

/-- Branch-parameterized reduced centralized regulation bid for a single bidding period. -/
def reducedCentralizedRegBidWithVar
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (μbarZ η φ ρ_c Q : ℝ) : ℝ :=
  let TT := oneWayTravelTime q ρ_c
  let R := primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC
  let r := swappingReorderCorrected TT μbar ρ_s σbar εS
  centralizedRegUpperBound lamC lamS R r ρ_s Q (TT * μbarZ)
    (correctedInTransitVariance TT μbarZ ρ_s Q) η εB

/-- Definitional expansion of `reducedCentralizedRegBidWithVar`. -/
theorem reducedCentralizedRegBidWithVar_def
    (q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η φ ρ_c Q : ℝ) :
    reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η φ ρ_c Q =
      centralizedRegUpperBound lamC lamS
        (primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC)
        (swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS)
        ρ_s Q (oneWayTravelTime q ρ_c * μbarZ)
        (correctedInTransitVariance (oneWayTravelTime q ρ_c) μbarZ ρ_s Q) η εB := by rfl

/-- Reduced centralized regulation bid using `phiContinuous` at the crossover threshold. -/
def reducedCentralizedRegBid
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (μbarZ η ρ_c Q : ℝ) : ℝ :=
  let Δ := roundTripPlusChargeTime q ρ_c TC
  let ν := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
  let φ := phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2) ν Q
  reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η φ ρ_c Q

/-- Definitional expansion of `reducedCentralizedRegBid`. -/
theorem reducedCentralizedRegBid_def
    (q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η ρ_c Q : ℝ) :
    reducedCentralizedRegBid q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η ρ_c Q =
      reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB μbarZ η
        (phiContinuous q ρ_c TC ρ_s μbar (σbar ^ 2)
          (phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) Q)
        ρ_c Q := by rfl

/-- Reduced centralized cost density parameterized by an arbitrary deficit-variance branch
`φFn : ℝ → ℝ → ℝ` of `(ρ_c, Q)`. -/
def reducedCentralizedCostWithVar {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) (φFn : ℝ → ℝ → ℝ) (ρ_c Q : ℝ) : ℝ :=
  let φ := φFn ρ_c Q
  let TT := oneWayTravelTime q ρ_c
  let R := primaryStockLowerBound q ρ_c TC μbar Q ρ_s φ εC
  let r := swappingReorderCorrected TT μbar ρ_s σbar εS
  let Bbar : 𝒵 → ℝ := fun z ↦
    reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
      (μbarZ z) (η z) φ ρ_c Q
  centralizedCostDensity cE κ μbarZN BC cC cBat cT R r Q ρ_s ρ_c p Bbar

/-- Definitional expansion of `reducedCentralizedCostWithVar`. -/
theorem reducedCentralizedCostWithVar_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) (φFn : ℝ → ℝ → ℝ) (ρ_c Q : ℝ) :
    reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η φFn ρ_c Q =
      centralizedCostDensity cE κ μbarZN BC cC cBat cT
        (primaryStockLowerBound q ρ_c TC μbar Q ρ_s (φFn ρ_c Q) εC)
        (swappingReorderCorrected (oneWayTravelTime q ρ_c) μbar ρ_s σbar εS)
        Q ρ_s ρ_c p (fun z ↦
          reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
            (μbarZ z) (η z) (φFn ρ_c Q) ρ_c Q) := by rfl

/-- Reduced centralized cost density instantiated with the full piecewise variance
`phiContinuous`. -/
def reducedCentralizedCost {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) (ρ_c Q : ℝ) : ℝ :=
  reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
    (fun ρc q_ ↦
      phiContinuous q ρc TC ρ_s μbar (σbar ^ 2)
        (phiThreshold (roundTripPlusChargeTime q ρc TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) q_)
    ρ_c Q

/-- Definitional expansion of `reducedCentralizedCost`. -/
theorem reducedCentralizedCost_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) (ρ_c Q : ℝ) :
    reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q =
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦
          phiContinuous q ρc TC ρ_s μbar (σbar ^ 2)
            (phiThreshold (roundTripPlusChargeTime q ρc TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) q_)
        ρ_c Q := by rfl

/-- On the low-`Q` branch `Q ≤ ν`, `reducedCentralizedCost` agrees with
`reducedCentralizedCostWithVar` instantiated with `phiContinuousLow`. -/
theorem reducedCentralizedCost_eq_low_of_le {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) {ρ_c Q : ℝ}
    (hQ : Q ≤ phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s)) :
    reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q =
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦ phiContinuousLow q ρc TC ρ_s (σbar ^ 2) q_) ρ_c Q := by
  rw [reducedCentralizedCost_def, reducedCentralizedCostWithVar_def,
    reducedCentralizedCostWithVar_def]
  simp only [phiContinuous_of_le hQ]

/-- On the high-`Q` branch `ν < Q`, `reducedCentralizedCost` agrees with
`reducedCentralizedCostWithVar` instantiated with `phiContinuousHigh`. -/
theorem reducedCentralizedCost_eq_high_of_gt {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ)
    (p μbarZ η : 𝒵 → ℝ) {ρ_c Q : ℝ}
    (hQ : phiThreshold (roundTripPlusChargeTime q ρ_c TC) (σbar ^ 2 / ρ_s) (μbar / ρ_s) < Q) :
    reducedCentralizedCost cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η ρ_c Q =
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦ phiContinuousHigh q ρc TC ρ_s μbar q_) ρ_c Q := by
  rw [reducedCentralizedCost_def, reducedCentralizedCostWithVar_def,
    reducedCentralizedCostWithVar_def]
  simp only [phiContinuous_of_gt hQ]

/-- Reduced decentralized battery density using `decentralizedSpareCorrected`. -/
def reducedDecentralizedBattery (TC μbar ρ_s σbar εBS : ℝ) : ℝ :=
  decentralizedBatteryDensity (decentralizedSpareCorrected TC μbar ρ_s σbar εBS)

/-- Definitional expansion of `reducedDecentralizedBattery`. -/
theorem reducedDecentralizedBattery_def (TC μbar ρ_s σbar εBS : ℝ) :
    reducedDecentralizedBattery TC μbar ρ_s σbar εBS =
      decentralizedBatteryDensity (decentralizedSpareCorrected TC μbar ρ_s σbar εBS) := by rfl

/-- Reduced decentralized cost density using `decentralizedSpareCorrected` and the
aggregate-consistent capacity bound `decentralizedRegUpperBoundAggregate`. -/
def reducedDecentralizedCost {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat : ℝ)
    (TC μbar ρ_s σbar εBS lamS : ℝ) (p η : 𝒵 → ℝ) : ℝ :=
  let rB := decentralizedSpareCorrected TC μbar ρ_s σbar εBS
  let BbarB : 𝒵 → ℝ := fun z ↦
    decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar (η z) εBS
  decentralizedCostDensity cE κ μbarZN BC cI cBat ρ_s rB p BbarB

/-- Definitional expansion of `reducedDecentralizedCost`. -/
theorem reducedDecentralizedCost_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat : ℝ)
    (TC μbar ρ_s σbar εBS lamS : ℝ) (p η : 𝒵 → ℝ) :
    reducedDecentralizedCost cE κ μbarZN BC cI cBat TC μbar ρ_s σbar εBS lamS p η =
      decentralizedCostDensity cE κ μbarZN BC cI cBat ρ_s
        (decentralizedSpareCorrected TC μbar ρ_s σbar εBS) p
        (fun z ↦ decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar (η z) εBS) := by rfl

/-- In `reducedDecentralizedCost`, the regulation bid matches `lamS * rB / η z` under the
aggregate normal spare stock `rB = decentralizedSpareCorrected ...`. -/
theorem decentralizedRegUpperBoundAggregate_eq_mul_spare {lamS TC μbar ρ_s σbar η_z εBS : ℝ} :
    decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar η_z εBS =
      lamS * decentralizedSpareCorrected TC μbar ρ_s σbar εBS / η_z := by
  rw [decentralizedRegUpperBoundAggregate_def, decentralizedSpareCorrected_def]

/-- Reduced decentralized cost density under the per-station normal model, pairing
`decentralizedSparePaperRHS` with `decentralizedRegUpperBoundCorrected`. -/
def reducedDecentralizedCostPerStation {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat : ℝ)
    (TC μbar ρ_s σbar εBS lamS : ℝ) (p η : 𝒵 → ℝ) : ℝ :=
  let rB := decentralizedSparePaperRHS TC μbar ρ_s σbar εBS
  let BbarB : 𝒵 → ℝ := fun z ↦
    decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar (η z) εBS
  decentralizedCostDensity cE κ μbarZN BC cI cBat ρ_s rB p BbarB

/-- Definitional expansion of `reducedDecentralizedCostPerStation`. -/
theorem reducedDecentralizedCostPerStation_def {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cI cBat : ℝ)
    (TC μbar ρ_s σbar εBS lamS : ℝ) (p η : 𝒵 → ℝ) :
    reducedDecentralizedCostPerStation cE κ μbarZN BC cI cBat TC μbar ρ_s σbar εBS lamS p η =
      decentralizedCostDensity cE κ μbarZN BC cI cBat ρ_s
        (decentralizedSparePaperRHS TC μbar ρ_s σbar εBS) p
        (fun z ↦ decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar (η z) εBS) := by rfl

/-! ### Spatial Integral Objective and Pointwise Minimization Equivalence -/

/-- Total regional infrastructure cost `J^{CA} = ∫ l in Ω, C l (ρ_c l) (Q l)`. -/
def totalInfraCost (Ω : Set (ℝ × ℝ)) (C : (ℝ × ℝ) → ℝ → ℝ → ℝ)
    (ρ_c Q : (ℝ × ℝ) → ℝ) : ℝ :=
  ∫ l in Ω, C l (ρ_c l) (Q l)

/-- Definitional expansion of `totalInfraCost`. -/
theorem totalInfraCost_def (Ω : Set (ℝ × ℝ)) (C : (ℝ × ℝ) → ℝ → ℝ → ℝ)
    (ρ_c Q : (ℝ × ℝ) → ℝ) :
    totalInfraCost Ω C ρ_c Q = ∫ l in Ω, C l (ρ_c l) (Q l) := by rfl

/-- On a finite-volume measurable region `Ω`, constant policies with constant local cost `C₀` are
integrable and yield total cost `volume.real Ω * C₀`. -/
theorem totalInfraCost_const {Ω : Set (ℝ × ℝ)} {C : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    {ρ_c₀ Q₀ C₀ : ℝ} (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤)
    (hC : ∀ l ∈ Ω, C l ρ_c₀ Q₀ = C₀) :
    IntegrableOn (fun l ↦ C l ρ_c₀ Q₀) Ω ∧
      totalInfraCost Ω C (fun _ ↦ ρ_c₀) (fun _ ↦ Q₀) = volume.real Ω * C₀ := by
  have hint : IntegrableOn (fun l ↦ C l ρ_c₀ Q₀) Ω :=
    (integrableOn_const (C := C₀) (hs := hΩ)).congr_fun
      (fun l hl ↦ (hC l hl).symm) hΩm
  refine ⟨hint, ?_⟩
  rw [totalInfraCost_def, setIntegral_congr_fun hΩm hC, setIntegral_const, smul_eq_mul]

/-- Over a single diamond service district of radius `districtRadius ρ_c₀` (`0 < ρ_c₀`), constant
policies with cost density `C₀` yield total cost `ρ_c₀⁻¹ * C₀`. -/
theorem totalInfraCost_diamondDistrict {C : (ℝ × ℝ) → ℝ → ℝ → ℝ} {ρ_c₀ Q₀ C₀ : ℝ}
    (hρ : 0 < ρ_c₀)
    (hC : ∀ l ∈ diamondDistrict (districtRadius ρ_c₀), C l ρ_c₀ Q₀ = C₀) :
    totalInfraCost (diamondDistrict (districtRadius ρ_c₀)) C (fun _ ↦ ρ_c₀) (fun _ ↦ Q₀) =
      ρ_c₀⁻¹ * C₀ := by
  have htop : volume (diamondDistrict (districtRadius ρ_c₀)) ≠ ⊤ :=
    (isCompact_diamondDistrict _).measure_lt_top.ne
  rw [(totalInfraCost_const (measurableSet_diamondDistrict _) htop hC).2,
    volume_real_diamondDistrict_districtRadius hρ]

/-- Pointwise dominance on a measurable region `Ω` implies inequality of total spatial costs
when both integrands are integrable on `Ω`. -/
theorem totalInfraCost_le_of_pointwise_le {Ω : Set (ℝ × ℝ)} {C : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    {ρ_c_opt Q_opt ρ_c Q : (ℝ × ℝ) → ℝ} (hΩm : MeasurableSet Ω)
    (hint₁ : IntegrableOn (fun l ↦ C l (ρ_c_opt l) (Q_opt l)) Ω)
    (hint₂ : IntegrableOn (fun l ↦ C l (ρ_c l) (Q l)) Ω)
    (hle : ∀ l ∈ Ω, C l (ρ_c_opt l) (Q_opt l) ≤ C l (ρ_c l) (Q l)) :
    totalInfraCost Ω C ρ_c_opt Q_opt ≤ totalInfraCost Ω C ρ_c Q := by
  rw [totalInfraCost_def, totalInfraCost_def]
  exact setIntegral_mono_on hint₁ hint₂ hΩm hle

/-- If an integrable pointwise minimizer `(ρ_c_opt, Q_opt)` exists across `F l` on `Ω`, then
the infimum of `totalInfraCost Ω C ρ_c Q` over all feasible integrable `(ρ_c, Q)` equals
`∫ l in Ω, sInf { v : ℝ | ∃ d ∈ F l, v = C l d.1 d.2 }`. -/
theorem sInf_totalInfraCost_eq_integral_sInf {Ω : Set (ℝ × ℝ)} {C : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    {F : (ℝ × ℝ) → Set (ℝ × ℝ)} {ρ_c_opt Q_opt : (ℝ × ℝ) → ℝ}
    (hΩm : MeasurableSet Ω)
    (hopt_mem : ∀ l ∈ Ω, (ρ_c_opt l, Q_opt l) ∈ F l)
    (hopt_min : ∀ l ∈ Ω, ∀ d ∈ F l, C l (ρ_c_opt l) (Q_opt l) ≤ C l d.1 d.2)
    (hopt_int : IntegrableOn (fun l ↦ C l (ρ_c_opt l) (Q_opt l)) Ω) :
    sInf { J : ℝ | ∃ (ρ_c Q : (ℝ × ℝ) → ℝ),
        (∀ l ∈ Ω, (ρ_c l, Q l) ∈ F l) ∧
        IntegrableOn (fun l ↦ C l (ρ_c l) (Q l)) Ω ∧
        J = totalInfraCost Ω C ρ_c Q } =
      ∫ l in Ω, sInf { v : ℝ | ∃ d ∈ F l, v = C l d.1 d.2 } := by
  set S : Set ℝ := { J : ℝ | ∃ (ρ_c Q : (ℝ × ℝ) → ℝ),
    (∀ l ∈ Ω, (ρ_c l, Q l) ∈ F l) ∧
    IntegrableOn (fun l ↦ C l (ρ_c l) (Q l)) Ω ∧
    J = totalInfraCost Ω C ρ_c Q }
  have hS_mem : totalInfraCost Ω C ρ_c_opt Q_opt ∈ S :=
    ⟨ρ_c_opt, Q_opt, hopt_mem, hopt_int, rfl⟩
  have hS_lb : ∀ J ∈ S, totalInfraCost Ω C ρ_c_opt Q_opt ≤ J := by
    rintro J ⟨ρ_c, Q, hmem, hint, rfl⟩
    exact totalInfraCost_le_of_pointwise_le hΩm hopt_int hint
      fun l hl ↦ hopt_min l hl (ρ_c l, Q l) (hmem l hl)
  have hS_eq : sInf S = totalInfraCost Ω C ρ_c_opt Q_opt :=
    le_antisymm (csInf_le ⟨_, hS_lb⟩ hS_mem) (le_csInf ⟨_, hS_mem⟩ hS_lb)
  have hpt : ∀ l ∈ Ω,
      sInf { v : ℝ | ∃ d ∈ F l, v = C l d.1 d.2 } = C l (ρ_c_opt l) (Q_opt l) := by
    intro l hl
    set V : Set ℝ := { v : ℝ | ∃ d ∈ F l, v = C l d.1 d.2 }
    have hV_mem : C l (ρ_c_opt l) (Q_opt l) ∈ V := ⟨(ρ_c_opt l, Q_opt l), hopt_mem l hl, rfl⟩
    have hV_lb : ∀ v ∈ V, C l (ρ_c_opt l) (Q_opt l) ≤ v := by
      rintro v ⟨d, hd, rfl⟩
      exact hopt_min l hl d hd
    exact le_antisymm (csInf_le ⟨_, hV_lb⟩ hV_mem) (le_csInf ⟨_, hV_mem⟩ hV_lb)
  rw [hS_eq, totalInfraCost_def]
  exact (setIntegral_congr_fun hΩm hpt).symm

/-! ### Piecewise C^2 Smoothness and Corner Jump at the Threshold `Q = ν` -/

private lemma contDiffAt_oneWayTravelTime (q : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ oneWayTravelTime q y.1) x := by
  simp_rw [oneWayTravelTime_def]
  by_cases hq : q = 0
  · simp only [hq, mul_zero, zero_mul, div_zero]
    exact contDiffAt_const
  · have hsqrt : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ √y.1) x :=
      contDiffAt_fst.sqrt hx1.ne'
    have hden : 3 * q * √x.1 ≠ 0 := by positivity [hq, hx1]
    exact contDiffAt_const.div (contDiffAt_const.mul hsqrt) hden

private lemma contDiffAt_sqrt_oneWayTravelTime (q : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ √(oneWayTravelTime q y.1)) x := by
  by_cases hq : 0 < q
  · exact (contDiffAt_oneWayTravelTime q hx1).sqrt (oneWayTravelTime_pos hq hx1).ne'
  · have hqle : q ≤ 0 := le_of_not_gt hq
    have hev : (fun y : ℝ × ℝ ↦ √(oneWayTravelTime q y.1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx1] with y hy
      have hy0 : oneWayTravelTime q y.1 ≤ 0 := by
        rw [oneWayTravelTime_def]
        exact div_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hqle)
            (Real.sqrt_nonneg _))
      exact Real.sqrt_eq_zero_of_nonpos hy0
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma contDiffAt_roundTripPlusChargeTime (q TC : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ roundTripPlusChargeTime q y.1 TC) x := by
  simp_rw [roundTripPlusChargeTime_def]
  exact (contDiffAt_const.mul (contDiffAt_oneWayTravelTime q hx1)).add contDiffAt_const

private lemma contDiffAt_phiContinuousLow (q TC ρ_s σbar : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ phiContinuousLow q y.1 TC ρ_s (σbar ^ 2) y.2) x := by
  simp_rw [phiContinuousLow_def]
  have hΔ := contDiffAt_roundTripPlusChargeTime q TC hx1
  have h1 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ σbar ^ 2 / y.1) x :=
    contDiffAt_const.div contDiffAt_fst hx1.ne'
  have h2 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ (y.2 ^ 2 - 1) / 6) x :=
    ((contDiffAt_snd.pow 2).sub contDiffAt_const).div_const 6
  have h3 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ ρ_s / y.1) x :=
    contDiffAt_const.div contDiffAt_fst hx1.ne'
  exact (h1.mul hΔ).add (h2.mul h3)

private lemma contDiffAt_phiContinuousHigh (q TC ρ_s μbar : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ phiContinuousHigh q y.1 TC ρ_s μbar y.2) x := by
  simp_rw [phiContinuousHigh_def]
  have hΔ := contDiffAt_roundTripPlusChargeTime q TC hx1
  have h1 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ μbar / y.1) x :=
    contDiffAt_const.div contDiffAt_fst hx1.ne'
  have h2 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ μbar ^ 2 / (ρ_s * y.1)) x := by
    by_cases hρs : ρ_s = 0
    · simp only [hρs, zero_mul, div_zero]
      exact contDiffAt_const
    · exact contDiffAt_const.div (contDiffAt_const.mul contDiffAt_fst) (mul_ne_zero hρs hx1.ne')
  exact ((hΔ.mul h1).mul contDiffAt_snd).sub ((hΔ.pow 2).mul h2)

private lemma contDiffAt_reducedCentralizedCostWithVar_of_phi {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (p μbarZ η : 𝒵 → ℝ)
    {φFn : ℝ → ℝ → ℝ} {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hφ_cd : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ φFn y.1 y.2) x)
    (hφ_pos : 0 < φFn x.1 x.2)
    (hreg : ∀ z, p z ≠ 0 →
      0 < correctedInTransitVariance (oneWayTravelTime q x.1) (μbarZ z) ρ_s x.2 ∧ η z ≠ 0) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η φFn y.1 y.2) x := by
  have hTT := contDiffAt_oneWayTravelTime q hx1
  have hsqrtTT := contDiffAt_sqrt_oneWayTravelTime q hx1
  have hsqrtφ : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦ √(φFn y.1 y.2)) x := hφ_cd.sqrt hφ_pos.ne'
  have hR : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      primaryStockLowerBound q y.1 TC μbar y.2 ρ_s (φFn y.1 y.2) εC) x := by
    simp_rw [primaryStockLowerBound_def]
    exact (((hTT.add contDiffAt_const).mul contDiffAt_const).add
      (contDiffAt_snd.mul contDiffAt_const)).add
      ((contDiffAt_const.mul hsqrtφ).mul contDiffAt_fst)
  have hr : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      swappingReorderCorrected (oneWayTravelTime q y.1) μbar ρ_s σbar εS) x := by
    simp_rw [swappingReorderCorrected_def]
    exact ((hTT.mul contDiffAt_const).sub contDiffAt_const).add
      ((contDiffAt_const.mul hsqrtTT).mul contDiffAt_const)
  have hbat : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      cBat * centralizedBatteryDensity
        (primaryStockLowerBound q y.1 TC μbar y.2 ρ_s (φFn y.1 y.2) εC)
        (swappingReorderCorrected (oneWayTravelTime q y.1) μbar ρ_s σbar εS) y.2 ρ_s) x := by
    simp_rw [centralizedBatteryDensity_def]
    exact contDiffAt_const.mul ((hR.add hr).add (contDiffAt_snd.mul contDiffAt_const))
  have htr : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      roundTripTransportCost cT κ μbarZN y.1 y.2) x := by
    simp_rw [roundTripTransportCost_def]
    have hden : 3 * √x.1 * x.2 ≠ 0 := by positivity
    exact (contDiffAt_const.div
      ((contDiffAt_const.mul (contDiffAt_fst.sqrt hx1.ne')).mul contDiffAt_snd) hden).mul
      contDiffAt_const
  have hrev : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      regulationRevenue p (fun z ↦
        reducedCentralizedRegBidWithVar q TC ρ_s μbar σbar εC εS lamC lamS εB
          (μbarZ z) (η z) (φFn y.1 y.2) y.1 y.2)) x := by
    simp_rw [regulationRevenue_def]
    refine ContDiffAt.sum fun z _ ↦ ?_
    by_cases hpz : p z = 0
    · simp only [hpz, zero_mul]
      exact contDiffAt_const
    · obtain ⟨hvar, hη⟩ := hreg z hpz
      simp_rw [reducedCentralizedRegBidWithVar_def, centralizedRegUpperBound_def]
      have hvar_cd : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
          correctedInTransitVariance (oneWayTravelTime q y.1) (μbarZ z) ρ_s y.2) x := by
        simp_rw [correctedInTransitVariance_def]
        exact (hTT.mul contDiffAt_const).mul
          ((contDiffAt_const.mul contDiffAt_snd).sub (hTT.mul contDiffAt_const))
      have hsqrt_var := hvar_cd.sqrt hvar.ne'
      have hnum : ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
          lamC * primaryStockLowerBound q y.1 TC μbar y.2 ρ_s (φFn y.1 y.2) εC +
            lamS * (swappingReorderCorrected (oneWayTravelTime q y.1) μbar ρ_s σbar εS +
              ρ_s * y.2) -
            (lamC + lamS) * (oneWayTravelTime q y.1 * μbarZ z +
              (gaussianReal 0 1).quantile (1 - εB) *
                √(correctedInTransitVariance (oneWayTravelTime q y.1) (μbarZ z) ρ_s y.2))) x :=
        ((contDiffAt_const.mul hR).add
          (contDiffAt_const.mul (hr.add (contDiffAt_const.mul contDiffAt_snd)))).sub
          (contDiffAt_const.mul ((hTT.mul contDiffAt_const).add (contDiffAt_const.mul hsqrt_var)))
      exact contDiffAt_const.mul (hnum.div contDiffAt_const hη)
  simp_rw [reducedCentralizedCostWithVar_def, centralizedCostDensity_def]
  exact (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).add hbat).add htr).sub hrev

/-- On the low-`Q` positivity locus, `reducedCentralizedCostWithVar` with `phiContinuousLow`
is `C^2` smooth (twice continuously differentiable) when frequency regulation is active. -/
theorem contDiffAt_reducedCentralizedCostWithVar_low {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (p μbarZ η : 𝒵 → ℝ)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hφ : 0 < phiContinuousLow q x.1 TC ρ_s (σbar ^ 2) x.2)
    (hreg : ∀ z, 0 < correctedInTransitVariance (oneWayTravelTime q x.1) (μbarZ z) ρ_s x.2 ∧
      η z ≠ 0) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦ phiContinuousLow q ρc TC ρ_s (σbar ^ 2) q_) y.1 y.2) x :=
  contDiffAt_reducedCentralizedCostWithVar_of_phi cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η hx1 hx2
    (contDiffAt_phiContinuousLow q TC ρ_s σbar hx1) hφ (fun z _ ↦ hreg z)

/-- On the high-`Q` positivity locus, `reducedCentralizedCostWithVar` with `phiContinuousHigh`
is `C^2` smooth when frequency regulation is active. -/
theorem contDiffAt_reducedCentralizedCostWithVar_high {𝒵 𝒩 : Type*} [Fintype 𝒵] [Fintype 𝒩]
    (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (p μbarZ η : 𝒵 → ℝ)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hφ : 0 < phiContinuousHigh q x.1 TC ρ_s μbar x.2)
    (hreg : ∀ z, 0 < correctedInTransitVariance (oneWayTravelTime q x.1) (μbarZ z) ρ_s x.2 ∧
      η z ≠ 0) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦ phiContinuousHigh q ρc TC ρ_s μbar q_) y.1 y.2) x :=
  contDiffAt_reducedCentralizedCostWithVar_of_phi cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η hx1 hx2
    (contDiffAt_phiContinuousHigh q TC ρ_s μbar hx1) hφ (fun z _ ↦ hreg z)

/-- Standalone `p = 0` `C^2` smoothness of `reducedCentralizedCostWithVar` on the low-`Q`
positivity locus without regulation-variance or `η` hypotheses. -/
theorem contDiffAt_reducedCentralizedCostWithVar_low_noReg {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (μbarZ η : 𝒵 → ℝ)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hφ : 0 < phiContinuousLow q x.1 TC ρ_s (σbar ^ 2) x.2) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η
        (fun ρc q_ ↦ phiContinuousLow q ρc TC ρ_s (σbar ^ 2) q_) y.1 y.2) x :=
  contDiffAt_reducedCentralizedCostWithVar_of_phi cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η hx1 hx2
    (contDiffAt_phiContinuousLow q TC ρ_s σbar hx1) hφ (fun _ hp0 ↦ absurd rfl hp0)

/-- Standalone `p = 0` `C^2` smoothness of `reducedCentralizedCostWithVar` on the high-`Q`
positivity locus without regulation-variance or `η` hypotheses. -/
theorem contDiffAt_reducedCentralizedCostWithVar_high_noReg {𝒵 𝒩 : Type*}
    [Fintype 𝒵] [Fintype 𝒩] (cE κ : 𝒩 → ℝ) (μbarZN : 𝒵 → 𝒩 → ℝ) (BC cC cBat cT : ℝ)
    (q TC ρ_s μbar σbar εC εS lamC lamS εB : ℝ) (μbarZ η : 𝒵 → ℝ)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hφ : 0 < phiContinuousHigh q x.1 TC ρ_s μbar x.2) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η
        (fun ρc q_ ↦ phiContinuousHigh q ρc TC ρ_s μbar q_) y.1 y.2) x :=
  contDiffAt_reducedCentralizedCostWithVar_of_phi cE κ μbarZN BC cC cBat cT
    q TC ρ_s μbar σbar εC εS lamC lamS εB 0 μbarZ η hx1 hx2
    (contDiffAt_phiContinuousHigh q TC ρ_s μbar hx1) hφ (fun _ hp0 ↦ absurd rfl hp0)

/-- Low-`Q` branch `Δ * σ_sq + (Q ^ 2 - 1) / 6` of the per-station piecewise variance. -/
def phiStationLow (Δ σ_sq Q : ℝ) : ℝ := Δ * σ_sq + (Q ^ 2 - 1) / 6

/-- Definitional expansion of `phiStationLow`. -/
theorem phiStationLow_def (Δ σ_sq Q : ℝ) :
    phiStationLow Δ σ_sq Q = Δ * σ_sq + (Q ^ 2 - 1) / 6 := by rfl

/-- High-`Q` branch `Q * Δ * μ - (Δ * μ) ^ 2` of the per-station piecewise variance. -/
def phiStationHigh (Δ μ Q : ℝ) : ℝ := Q * Δ * μ - (Δ * μ) ^ 2

/-- Definitional expansion of `phiStationHigh`. -/
theorem phiStationHigh_def (Δ μ Q : ℝ) :
    phiStationHigh Δ μ Q = Q * Δ * μ - (Δ * μ) ^ 2 := by rfl

/-- Derivative of `phiStationLow Δ σ_sq` at `Q` is `Q / 3`. -/
theorem hasDerivAt_phiStationLow (Δ σ_sq Q : ℝ) :
    HasDerivAt (phiStationLow Δ σ_sq) (Q / 3) Q := by
  have heq : phiStationLow Δ σ_sq = fun x ↦ Δ * σ_sq + (x ^ 2 - 1) / 6 :=
    funext (phiStationLow_def Δ σ_sq)
  rw [heq]
  have h := (((hasDerivAt_pow 2 Q).sub_const 1).div_const 6).const_add (Δ * σ_sq)
  convert h using 1
  ring

/-- Derivative of `phiStationHigh Δ μ` at `Q` is `Δ * μ`. -/
theorem hasDerivAt_phiStationHigh (Δ μ Q : ℝ) :
    HasDerivAt (phiStationHigh Δ μ) (Δ * μ) Q := by
  have heq : phiStationHigh Δ μ = fun x ↦ x * (Δ * μ) - (Δ * μ) ^ 2 :=
    funext fun x ↦ by rw [phiStationHigh_def]; ring
  rw [heq]
  simpa using ((hasDerivAt_id Q).mul_const (Δ * μ)).sub_const ((Δ * μ) ^ 2)

/-- Left derivative of `phiStation` at the threshold `ν = phiThreshold Δ σ_sq μ` equals `ν / 3`. -/
theorem hasDerivWithinAt_phiStation_Iic (Δ σ_sq μ : ℝ) :
    let ν := phiThreshold Δ σ_sq μ
    HasDerivWithinAt (phiStation Δ σ_sq μ ν) (ν / 3) (Iic ν) ν := by
  intro ν
  refine (hasDerivAt_phiStationLow Δ σ_sq ν).hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    rw [phiStation_of_le hx, phiStationLow_def]
  · rw [phiStation_of_le le_rfl, phiStationLow_def]

/-- Right derivative of `phiStation` at `ν = phiThreshold Δ σ_sq μ` equals `Δ * μ` whenever the
discriminant is nonnegative. -/
theorem hasDerivWithinAt_phiStation_Ici {Δ σ_sq μ : ℝ}
    (hdisc : 0 ≤ 12 * (Δ * μ) ^ 2 - 24 * Δ * σ_sq + 4) :
    let ν := phiThreshold Δ σ_sq μ
    HasDerivWithinAt (phiStation Δ σ_sq μ ν) (Δ * μ) (Ici ν) ν := by
  intro ν
  refine (hasDerivAt_phiStationHigh Δ μ ν).hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
    · rw [phiStation_of_le le_rfl, phiStationHigh_def,
        phiStation_branches_eq_at_phiThreshold hdisc]
    · rw [phiStation_of_gt hlt, phiStationHigh_def]
  · rw [phiStation_of_le le_rfl, phiStationHigh_def,
      phiStation_branches_eq_at_phiThreshold hdisc]

/-- Exact slope jump `(Δ * μ) - (ν / 3)` between the high-`Q` and low-`Q` branches of
`phiStation` at `ν = phiThreshold Δ σ_sq μ`. -/
theorem phiStation_highDeriv_sub_lowDeriv_at_threshold (Δ σ_sq μ : ℝ) :
    Δ * μ - phiThreshold Δ σ_sq μ / 3 =
      (1 / 3 : ℝ) * √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) := by
  rw [phiThreshold_def]
  ring

/-- Whenever `0 < 3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1`, `phiStation` is not differentiable at
the threshold `ν = phiThreshold Δ σ_sq μ`. -/
theorem not_differentiableAt_phiStation_at_threshold {Δ σ_sq μ : ℝ}
    (hpos : 0 < 3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) :
    let ν := phiThreshold Δ σ_sq μ
    ¬DifferentiableAt ℝ (phiStation Δ σ_sq μ ν) ν := by
  intro ν hdiff
  have hdisc : 0 ≤ 12 * (Δ * μ) ^ 2 - 24 * Δ * σ_sq + 4 := by linarith
  have hL : deriv (phiStation Δ σ_sq μ ν) ν = ν / 3 :=
    (hasDerivWithinAt_phiStation_Iic Δ σ_sq μ).derivWithin
      (uniqueDiffOn_Iic ν ν self_mem_Iic) ▸
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic ν ν self_mem_Iic) ▸ rfl
  have hR : deriv (phiStation Δ σ_sq μ ν) ν = Δ * μ := by
    have hd1 := (hasDerivWithinAt_phiStation_Ici hdisc).derivWithin
      (uniqueDiffOn_Ici ν ν self_mem_Ici)
    have hd2 := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici ν ν self_mem_Ici)
    exact (hdiff.hasDerivAt.deriv.symm.trans hd2.symm).symm ▸ hd1.symm ▸ rfl
  have hgap : (1 / 3 : ℝ) * √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) = 0 := by
    rw [← phiStation_highDeriv_sub_lowDeriv_at_threshold, ← hL, ← hR, sub_self]
  have hgt : 0 < (1 / 3 : ℝ) * √(3 * (Δ * μ) ^ 2 - 6 * Δ * σ_sq + 1) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)
  linarith

/-- Concrete Beijing baseline non-vacuity witness for piecewise `C^2` regularity of
`reducedCentralizedCostWithVar` on the high-`Q` branch at `(1 / 8, 30)` and corner
non-differentiability of `phiStation` at the threshold `Q = ν`. -/
theorem beijing_piecewiseRegularity_witness :
    let q : ℝ := 30
    let ρ_s : ℝ := 1 / 25
    let TC : ℝ := 39 / 50
    let μbar : ℝ := 142 / 625
    let σbar : ℝ := 371 / 500
    let lamC : ℝ := 41
    let lamS : ℝ := 7
    let εC : ℝ := 3 / 100
    let εS : ℝ := 3 / 100
    let εB : ℝ := 3 / 100
    let BC : ℝ := 60
    let cC : ℝ := 111 / 10
    let cBat : ℝ := 1 / 10
    let cT : ℝ := 113 / 100
    let cE : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 68 / 1000 else 223 / 1000
    let κ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 17 / 24 else 7 / 24
    let μbarZN : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ μbar
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 50
    let μbarZ : Fin 1 → ℝ := fun _ ↦ μbar
    let η : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Δ : ℝ := roundTripPlusChargeTime q (1 / 8) TC
    let ν : ℝ := phiThreshold Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s)
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ ↦
      reducedCentralizedCostWithVar cE κ μbarZN BC cC cBat cT
        q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η
        (fun ρc q_ ↦ phiContinuousHigh q ρc TC ρ_s μbar q_) y.1 y.2) (1 / 8, 30) ∧
      ¬DifferentiableAt ℝ (phiStation Δ (σbar ^ 2 / ρ_s) (μbar / ρ_s) ν) ν := by
  intro q ρ_s TC μbar σbar lamC lamS εC εS εB BC cC cBat cT cE κ μbarZN p μbarZ η Δ ν
  have htt : oneWayTravelTime q (1 / 8) = 2 / 45 :=
    beijing_stationInventory_witness.1
  have hdelta : Δ = 391 / 450 :=
    beijing_stationInventory_witness.2.1
  refine ⟨contDiffAt_reducedCentralizedCostWithVar_high cE κ μbarZN BC cC cBat cT
      q TC ρ_s μbar σbar εC εS lamC lamS εB p μbarZ η (by norm_num) (by norm_num) ?_ ?_,
    not_differentiableAt_phiStation_at_threshold ?_⟩
  · rw [phiContinuousHigh_def]
    change 0 < Δ * (μbar / (1 / 8)) * 30 - Δ ^ 2 * (μbar ^ 2 / (ρ_s * (1 / 8)))
    rw [hdelta]
    norm_num [μbar, ρ_s]
  · intro z
    refine ⟨?_, by norm_num [η]⟩
    rw [correctedInTransitVariance_def, htt]
    norm_num [μbarZ, μbar, ρ_s]
  · rw [hdelta]
    norm_num [μbar, σbar, ρ_s]

end

end Papers.arxiv_2511_14308
