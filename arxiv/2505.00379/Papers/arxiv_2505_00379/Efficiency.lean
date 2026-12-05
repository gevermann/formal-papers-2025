module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Wang, Germán Morales-España,
   "Vintage-Based Formulations in Multi-Year Investment Modelling for Energy Systems",
   arXiv:2505.00379 (v1), https://arxiv.org/abs/2505.00379v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2505_00379.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Implications of Omitting Vintage Indices from Production Variables

This module formalizes under standard Lean axioms the techno-economic analysis of omitting the
commissioning vintage index from operational production variables in the compact multi-year energy
investment formulation (`arXiv:2505.00379v1`).

We connect the aggregated capacity right-hand side of `CompactProgram` to single-period conversion
dispatch on `VintageConversionSpec`, analyze thermal producer efficiency representation via
fuel-adjusted variable cost parameters, establish exact dispatch and optimal-cost equivalence under
time-invariant conversion efficiencies, and prove output underestimation, conservative feasibility
inner approximation, demand shortfall, and strict partial-load cost sub-optimality when uniform
early-year, capacity-weighted average, or arithmetic-mean efficiencies approximate improving
conversion technologies such as electrolyzers.

## Main declarations

* `Papers.arxiv_2505_00379.CompactProgram.conversionSpecAt` and
  `Papers.arxiv_2505_00379.CompactProgram.compactCapTotal_conversionSpecAt`:
  induced conversion dispatch specification at `(a, y, k, b)` whose aggregate input capacity equals
  `CompactProgram.compactCapRHS`.
* `Papers.arxiv_2505_00379.fuelAdjustedVarCost`,
  `Papers.arxiv_2505_00379.vintageFuelExpenditure`, and
  `Papers.arxiv_2505_00379.vintageFuelExpenditure_eq_compactVarObjective`:
  producer thermal efficiency representation via flow variable costs and exact expenditure
  preservation under vintage-invariant thermal efficiencies.
* `Papers.arxiv_2505_00379.VintageConversionSpec.proportionalDispatch`,
  `Papers.arxiv_2505_00379.VintageConversionSpec.vintageCost_image_eq_compactCost_image`,
  and `Papers.arxiv_2505_00379.VintageConversionSpec.sInf_vintageCost_eq_sInf_compactCost`:
  aggregation and proportional disaggregation establishing exact dispatch equivalence when active
  vintages share a common conversion efficiency.
* `Papers.arxiv_2505_00379.VintageConversionSpec.IsImprovingEff`,
  `Papers.arxiv_2505_00379.VintageConversionSpec.compactOutput_lt_vintageOutput_of_lt`,
  `Papers.arxiv_2505_00379.VintageConversionSpec.vintageCost_le_compactCost_of_optimal_of_le`,
  and `Papers.arxiv_2505_00379.VintageConversionSpec.conservative_demand_shortfall`:
  monotone technology improvement, output underestimation, optimal-cost inflation, and conservative
  infeasibility under lower-bound (e.g. early-year) efficiencies.
* `Papers.arxiv_2505_00379.VintageConversionSpec.capWeightedEff`,
  `Papers.arxiv_2505_00379.VintageConversionSpec.arithMeanEff`,
  `Papers.arxiv_2505_00379.singleVintageDispatch`, and
  `Papers.arxiv_2505_00379.VintageConversionSpec.vintageCost_singleVintageDispatch_lt`:
  merit-order partial-load dispatch optimality and strict cost sub-optimality of uniform average or
  early-year efficiency approximations.
* `Papers.arxiv_2505_00379.electrolyzer2030to2040` and
  `Papers.arxiv_2505_00379.electrolyzer2030to2040_optimalCost_strict_hierarchy`:
  concrete two-vintage (`2030` and `2040`) electrolyzer benchmark quantifying exact vintage optimal
  cost (`3750`), average-efficiency compact cost (`30000 / 7`), and early-efficiency compact cost
  (`5000`).

## Source correspondence

* Section 2.3, Equation (6) and Section 2.3.1 (lines 144–160):
  `CompactProgram.conversionSpecAt`, `CompactProgram.compactCapTotal_conversionSpecAt`.
* Section 2.3.1, first bullet (lines 155–156):
  `fuelAdjustedVarCost`, `vintageFuelExpenditure`,
  `VintageProgram.varObjective_eq_vintageFuelExpenditure`,
  `vintageFuelExpenditure_eq_compactVarObjective`,
  `VintageConversionSpec.isCompactDispatchFeasible_of_vintage`,
  `VintageConversionSpec.isVintageDispatchFeasible_proportionalDispatch_of_const_eff`,
  `VintageConversionSpec.sInf_vintageCost_eq_sInf_compactCost`.
* Section 2.3.1, second bullet (lines 157–158):
  `VintageConversionSpec.IsImprovingEff`,
  `VintageConversionSpec.compactOutput_le_vintageOutput_of_le`,
  `VintageConversionSpec.compactOutput_lt_vintageOutput_of_lt`,
  `VintageConversionSpec.vintageCost_le_compactCost_of_optimal_of_le`,
  `VintageConversionSpec.conservative_demand_shortfall`,
  `VintageConversionSpec.capWeightedEff`, `VintageConversionSpec.arithMeanEff`,
  `VintageConversionSpec.isVintageDispatchOptimal_singleVintageDispatch`,
  `VintageConversionSpec.vintageCost_singleVintageDispatch_lt`,
  `electrolyzer2030to2040`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00379

/-! ### Bridge from compact active vintages to conversion dispatch specifications -/

namespace CompactProgram
section ConversionBridge
variable {A F K B : Type*} [DecidableEq A]

/-- Single-period conversion dispatch specification induced by a compact investment program `P` and
compact plan `x` at asset `a`, operational year `y`, representative period `k`, and block `b`. -/
def conversionSpecAt (P : CompactProgram A F K B) (a : A) (y : ℤ) (k : K) (b : B)
    (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ) (inputUnitCost outputDemand : ℝ) :
    VintageConversionSpec where
  activeVintages := P.activeVintages a y
  vintageCap := fun v ↦ P.availability a k b * P.capacity a y * x.availCompact a y v
  vintageEff := vintageEff
  inputUnitCost := inputUnitCost
  outputDemand := outputDemand

theorem conversionSpecAt_def (P : CompactProgram A F K B) (a : A) (y : ℤ) (k : K) (b : B)
    (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ) (inputUnitCost outputDemand : ℝ) :
    P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand =
      { activeVintages := P.activeVintages a y
        vintageCap := fun v ↦ P.availability a k b * P.capacity a y * x.availCompact a y v
        vintageEff := vintageEff
        inputUnitCost := inputUnitCost
        outputDemand := outputDemand } := by
  rfl

@[simp, grind =] theorem conversionSpecAt_activeVintages (P : CompactProgram A F K B) (a : A)
    (y : ℤ) (k : K) (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).activeVintages =
      P.activeVintages a y := by
  rfl

@[simp, grind =] theorem conversionSpecAt_vintageCap (P : CompactProgram A F K B) (a : A)
    (y : ℤ) (k : K) (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) (v : ℤ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).vintageCap v =
      P.availability a k b * P.capacity a y * x.availCompact a y v := by
  rfl

@[simp, grind =] theorem conversionSpecAt_vintageEff (P : CompactProgram A F K B) (a : A)
    (y : ℤ) (k : K) (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).vintageEff =
      vintageEff := by
  rfl

@[simp, grind =] theorem conversionSpecAt_inputUnitCost (P : CompactProgram A F K B) (a : A)
    (y : ℤ) (k : K) (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).inputUnitCost =
      inputUnitCost := by
  rfl

@[simp, grind =] theorem conversionSpecAt_outputDemand (P : CompactProgram A F K B) (a : A)
    (y : ℤ) (k : K) (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).outputDemand =
      outputDemand := by
  rfl

/-- Aggregate input capacity of `P.conversionSpecAt` coincides with the aggregated capacity
right-hand side `P.compactCapRHS x a y k b` of the compact formulation. -/
theorem compactCapTotal_conversionSpecAt (P : CompactProgram A F K B) (a : A) (y : ℤ) (k : K)
    (b : B) (x : CompactPlan A F K B) (vintageEff : ℤ → ℝ) (inputUnitCost outputDemand : ℝ) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).compactCapTotal =
      P.compactCapRHS x a y k b := by
  rw [VintageConversionSpec.compactCapTotal_def, CompactProgram.compactCapRHS_def]
  rfl

/-- Non-negative availability, unit capacity, and plan variables ensure non-negative vintage
capacities in `P.conversionSpecAt`. -/
theorem vintageCap_conversionSpecAt_nonneg (P : CompactProgram A F K B) (a : A) (y : ℤ) (k : K)
    (b : B) {x : CompactPlan A F K B} (hAvail : 0 ≤ P.availability a k b)
    (hCap : 0 ≤ P.capacity a y) (hx : x.IsNonneg) (vintageEff : ℤ → ℝ)
    (inputUnitCost outputDemand : ℝ) :
    ∀ v ∈ (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).activeVintages,
      0 ≤ (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).vintageCap v := by
  rw [CompactPlan.isNonneg_iff] at hx
  intro v _
  rw [conversionSpecAt_vintageCap]
  exact mul_nonneg (mul_nonneg hAvail hCap) (hx.2.2.1 a y v)

/-- Any capacity-feasible non-negative compact plan whose outgoing flow at `(a, y, k, b)` meets
`outputDemand` under uniform efficiency `eff` yields a feasible compact conversion dispatch. -/
theorem isCompactDispatchFeasible_conversionSpecAt_of_flow (P : CompactProgram A F K B)
    {a : A} {y : ℤ} {k : K} {b : B} {x : CompactPlan A F K B}
    (hy : y ∈ P.years) (ha : a ∈ P.compactInvAssets) (hp : a ∈ P.producerAssets y)
    (hk : k ∈ P.repPeriods y) (hb : b ∈ P.blocks k)
    (hFeas : P.IsCapacityFeasible x) (hx : x.IsNonneg)
    (vintageEff : ℤ → ℝ) (inputUnitCost outputDemand eff : ℝ)
    (hDemand : outputDemand ≤ eff * ∑ f ∈ P.outFlows a y, x.flow f k b) :
    (P.conversionSpecAt a y k b x vintageEff inputUnitCost outputDemand).IsCompactDispatchFeasible
      eff (∑ f ∈ P.outFlows a y, x.flow f k b) := by
  rw [VintageConversionSpec.isCompactDispatchFeasible_iff, compactCapTotal_conversionSpecAt,
    conversionSpecAt_outputDemand]
  rw [CompactProgram.isCapacityFeasible_iff] at hFeas
  rw [CompactPlan.isNonneg_iff] at hx
  exact ⟨Finset.sum_nonneg fun f _ ↦ hx.2.2.2 f k b, hFeas y hy a ha hp k hk b hb, hDemand⟩

end ConversionBridge
end CompactProgram

/-! ### Producer thermal efficiency representation via variable cost -/

/-- Fuel-adjusted variable cost per unit of producer output, defined as fuel price divided by
thermal efficiency. -/
noncomputable def fuelAdjustedVarCost (fuelPrice thermalEff : ℝ) : ℝ :=
  fuelPrice / thermalEff

theorem fuelAdjustedVarCost_def (fuelPrice thermalEff : ℝ) :
    fuelAdjustedVarCost fuelPrice thermalEff = fuelPrice / thermalEff := by
  rfl

/-- When producer output `genOutput` is generated from fuel input `fuelIn` at positive thermal
efficiency `thermalEff`, multiplying output by `fuelAdjustedVarCost` recovers exact fuel cost. -/
theorem fuelAdjustedVarCost_mul_of_output_eq (fuelPrice fuelIn genOutput : ℝ) {thermalEff : ℝ}
    (hEff : 0 < thermalEff) (hOut : genOutput = thermalEff * fuelIn) :
    fuelAdjustedVarCost fuelPrice thermalEff * genOutput = fuelPrice * fuelIn := by
  rw [fuelAdjustedVarCost_def, hOut, div_mul_eq_mul_div, mul_left_comm,
    mul_div_cancel_left₀ _ (ne_of_gt hEff)]

/-- At positive thermal efficiency `thermalEff`, charging `fuelAdjustedVarCost` per unit of
generated output `genOutput` equals paying `fuelPrice` on the required fuel input
`genOutput / thermalEff`. -/
theorem fuelAdjustedVarCost_mul_output (fuelPrice genOutput : ℝ) {thermalEff : ℝ}
    (hEff : 0 < thermalEff) :
    fuelAdjustedVarCost fuelPrice thermalEff * genOutput =
      fuelPrice * (genOutput / thermalEff) := by
  exact fuelAdjustedVarCost_mul_of_output_eq fuelPrice (genOutput / thermalEff) genOutput hEff
    (mul_div_cancel₀ genOutput (ne_of_gt hEff)).symm

/-- Total weighted fuel expenditure of vintage-indexed generation flows under flow-year fuel prices
`fuelPrice` and vintage-specific thermal efficiencies `vintageEff`. -/
noncomputable def vintageFuelExpenditure {A F K B : Type*} (VP : VintageProgram A F K B)
    (vx : VintagePlan A F K B) (fuelPrice : F → ℤ → ℝ) (vintageEff : F → ℤ → ℤ → ℝ) : ℝ :=
  ∑ f ∈ VP.flows, ∑ y ∈ VP.years, ∑ k ∈ VP.repPeriods y, ∑ b ∈ VP.blocks k, ∑ v ∈ VP.vintages,
    VP.rpWeight k * fuelPrice f y * VP.duration b *
      (vx.flowVintage f k b v / vintageEff f y v)

theorem vintageFuelExpenditure_def {A F K B : Type*} (VP : VintageProgram A F K B)
    (vx : VintagePlan A F K B) (fuelPrice : F → ℤ → ℝ) (vintageEff : F → ℤ → ℤ → ℝ) :
    vintageFuelExpenditure VP vx fuelPrice vintageEff =
      ∑ f ∈ VP.flows, ∑ y ∈ VP.years, ∑ k ∈ VP.repPeriods y, ∑ b ∈ VP.blocks k,
        ∑ v ∈ VP.vintages, VP.rpWeight k * fuelPrice f y * VP.duration b *
          (vx.flowVintage f k b v / vintageEff f y v) := by
  rfl

/-- In a `VintageProgram` whose variable cost is parameterized as `fuelAdjustedVarCost` of each
vintage's positive thermal efficiency, `VP.varObjective` equals `vintageFuelExpenditure`. -/
theorem VintageProgram.varObjective_eq_vintageFuelExpenditure {A F K B : Type*}
    (VP : VintageProgram A F K B) (vx : VintagePlan A F K B)
    (fuelPrice : F → ℤ → ℝ) (vintageEff : F → ℤ → ℤ → ℝ)
    (hEffPos : ∀ f ∈ VP.flows, ∀ y ∈ VP.years, ∀ v ∈ VP.vintages, 0 < vintageEff f y v)
    (hVarCost : ∀ f ∈ VP.flows, ∀ y ∈ VP.years, ∀ v ∈ VP.vintages,
      VP.variableCost f y v = fuelAdjustedVarCost (fuelPrice f y) (vintageEff f y v)) :
    VP.varObjective vx = vintageFuelExpenditure VP vx fuelPrice vintageEff := by
  rw [VintageProgram.varObjective_def, vintageFuelExpenditure_def]
  refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun y hy ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun v hv ↦ ?_
  have hterm := fuelAdjustedVarCost_mul_output (fuelPrice f y) (vx.flowVintage f k b v)
    (hEffPos f hf y hy v hv)
  rw [hVarCost f hf y hy v hv]
  calc VP.rpWeight k * fuelAdjustedVarCost (fuelPrice f y) (vintageEff f y v) *
        VP.duration b * vx.flowVintage f k b v
      = VP.rpWeight k * VP.duration b *
          (fuelAdjustedVarCost (fuelPrice f y) (vintageEff f y v) * vx.flowVintage f k b v) := by
        ring
    _ = VP.rpWeight k * VP.duration b *
          (fuelPrice f y * (vx.flowVintage f k b v / vintageEff f y v)) := by
        rw [hterm]
    _ = VP.rpWeight k * fuelPrice f y * VP.duration b *
          (vx.flowVintage f k b v / vintageEff f y v) := by
        ring

/-- When producer thermal efficiency is constant across vintages
(`vintageEff f y v = thermalEff f y` with `0 < thermalEff f y`) and `P.variableCost` is set to
`fuelAdjustedVarCost`, the total fuel expenditure of vintage-indexed generation equals
`P.varObjective` of the aggregated compact flow. -/
theorem vintageFuelExpenditure_eq_compactVarObjective {A F K B : Type*}
    (P : CompactProgram A F K B) (VP : VintageProgram A F K B)
    (vx : VintagePlan A F K B) (cx : CompactPlan A F K B)
    (fuelPrice thermalEff : F → ℤ → ℝ) (vintageEff : F → ℤ → ℤ → ℝ)
    (hFlows : VP.flows = P.flows) (hYears : VP.years = P.years)
    (hRep : ∀ y ∈ P.years, VP.repPeriods y = P.repPeriods y)
    (hBlocks : ∀ y ∈ P.years, ∀ k ∈ P.repPeriods y, VP.blocks k = P.blocks k)
    (hWeight : ∀ y ∈ P.years, ∀ k ∈ P.repPeriods y, VP.rpWeight k = P.rpWeight k)
    (hDur : ∀ y ∈ P.years, ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k, VP.duration b = P.duration b)
    (hEffPos : ∀ f ∈ P.flows, ∀ y ∈ P.years, 0 < thermalEff f y)
    (hConstEff : ∀ f ∈ P.flows, ∀ y ∈ P.years, ∀ v ∈ VP.vintages,
      vintageEff f y v = thermalEff f y)
    (hVarCost : ∀ f ∈ P.flows, ∀ y ∈ P.years,
      P.variableCost f y = fuelAdjustedVarCost (fuelPrice f y) (thermalEff f y))
    (hAggFlow : ∀ f ∈ P.flows, ∀ y ∈ P.years, ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
      cx.flow f k b = ∑ v ∈ VP.vintages, vx.flowVintage f k b v) :
    vintageFuelExpenditure VP vx fuelPrice vintageEff = P.varObjective cx := by
  rw [vintageFuelExpenditure_def, CompactProgram.varObjective_def, hFlows, hYears]
  refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  rw [hRep y hy]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hBlocks y hy k hk]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hsum : (∑ v ∈ VP.vintages, VP.rpWeight k * fuelPrice f y * VP.duration b *
      (vx.flowVintage f k b v / vintageEff f y v)) =
      P.rpWeight k * P.duration b *
        (fuelPrice f y * ((∑ v ∈ VP.vintages, vx.flowVintage f k b v) / thermalEff f y)) := by
    calc (∑ v ∈ VP.vintages, VP.rpWeight k * fuelPrice f y * VP.duration b *
            (vx.flowVintage f k b v / vintageEff f y v))
        = ∑ v ∈ VP.vintages, P.rpWeight k * P.duration b * fuelPrice f y *
            (vx.flowVintage f k b v / thermalEff f y) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [hWeight y hy k hk, hDur y hy k hk b hb, hConstEff f hf y hy v hv]
          ring
      _ = P.rpWeight k * P.duration b * fuelPrice f y *
            ∑ v ∈ VP.vintages, vx.flowVintage f k b v / thermalEff f y := by
          rw [← Finset.mul_sum]
      _ = P.rpWeight k * P.duration b *
            (fuelPrice f y * ((∑ v ∈ VP.vintages, vx.flowVintage f k b v) / thermalEff f y)) := by
          have hdiv : (∑ v ∈ VP.vintages, vx.flowVintage f k b v / thermalEff f y) =
              (∑ v ∈ VP.vintages, vx.flowVintage f k b v) / thermalEff f y := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
          rw [hdiv]
          ring
  rw [hsum, ← hAggFlow f hf y hy k hk b hb,
    ← fuelAdjustedVarCost_mul_output (fuelPrice f y) (cx.flow f k b) (hEffPos f hf y hy),
    ← hVarCost f hf y hy]
  ring

/-! ### Constant conversion efficiency: exact aggregation and disaggregation equivalence -/

namespace VintageConversionSpec

/-- Total vintage cost always equals compact cost evaluated on aggregate vintage input. -/
theorem vintageCost_eq_compactCost (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.vintageCost u = S.compactCost (S.vintageInputTotal u) := by
  rw [vintageCost_def, compactCost_def]

/-- Non-negative vintage capacities imply non-negative aggregate compact input capacity. -/
theorem compactCapTotal_nonneg (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) :
    0 ≤ S.compactCapTotal := by
  rw [compactCapTotal_def]
  exact Finset.sum_nonneg hCap

/-- Under non-negative input unit cost, the set of feasible vintage dispatch costs is bounded below
by `0`. -/
theorem bddBelow_vintageCost_image (S : VintageConversionSpec) (hCost : 0 ≤ S.inputUnitCost) :
    BddBelow (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change S.IsVintageDispatchFeasible u at hu
  rw [isVintageDispatchFeasible_iff] at hu
  rw [vintageCost_def, vintageInputTotal_def]
  exact mul_nonneg hCost (Finset.sum_nonneg fun v hv ↦ (hu.1 v hv).1)

/-- Under non-negative input unit cost, the set of feasible compact dispatch costs at any efficiency
`eff` is bounded below by `0`. -/
theorem bddBelow_compactCost_image (S : VintageConversionSpec) (eff : ℝ)
    (hCost : 0 ≤ S.inputUnitCost) :
    BddBelow (S.compactCost '' {z | S.IsCompactDispatchFeasible eff z}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  change S.IsCompactDispatchFeasible eff z at hz
  rw [isCompactDispatchFeasible_iff] at hz
  rw [compactCost_def]
  exact mul_nonneg hCost hz.1

/-- When all active vintages share a common conversion efficiency `eff`, vintage conversion output
equals `compactOutput eff` evaluated on aggregate input. -/
theorem vintageOutput_eq_compactOutput_of_const_eff (S : VintageConversionSpec) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) (u : ℤ → ℝ) :
    S.vintageOutput u = compactOutput eff (S.vintageInputTotal u) := by
  rw [vintageOutput_def, compactOutput_def, vintageInputTotal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hEff v hv]

/-- Aggregation under constant efficiency: any feasible vintage dispatch aggregates to a feasible
compact dispatch with identical input consumption, conversion output, and operational cost. -/
theorem isCompactDispatchFeasible_of_vintage (S : VintageConversionSpec) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) {u : ℤ → ℝ}
    (hu : S.IsVintageDispatchFeasible u) :
    S.IsCompactDispatchFeasible eff (S.vintageInputTotal u) := by
  rw [isVintageDispatchFeasible_iff] at hu
  rw [isCompactDispatchFeasible_iff]
  have hout := S.vintageOutput_eq_compactOutput_of_const_eff hEff u
  rw [compactOutput_def] at hout
  refine ⟨?_, ?_, hout ▸ hu.2⟩
  · rw [vintageInputTotal_def]
    exact Finset.sum_nonneg fun v hv ↦ (hu.1 v hv).1
  · rw [vintageInputTotal_def, compactCapTotal_def]
    exact Finset.sum_le_sum fun v hv ↦ (hu.1 v hv).2

/-- Proportional disaggregation of aggregate input `totalIn` across active vintages according to
each vintage's share of `S.compactCapTotal`. -/
noncomputable def proportionalDispatch (S : VintageConversionSpec) (totalIn : ℝ) (v : ℤ) : ℝ :=
  if S.compactCapTotal = 0 then 0 else totalIn * (S.vintageCap v / S.compactCapTotal)

theorem proportionalDispatch_def (S : VintageConversionSpec) (totalIn : ℝ) (v : ℤ) :
    S.proportionalDispatch totalIn v =
      if S.compactCapTotal = 0 then 0 else totalIn * (S.vintageCap v / S.compactCapTotal) := by
  rfl

/-- For any aggregate input `0 ≤ totalIn ≤ S.compactCapTotal` under non-negative vintage capacities,
`S.proportionalDispatch totalIn` satisfies vintage non-negativity and capacity bounds. -/
theorem proportionalDispatch_bounds (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {totalIn : ℝ}
    (hInNonneg : 0 ≤ totalIn) (hInLe : totalIn ≤ S.compactCapTotal) :
    ∀ v ∈ S.activeVintages,
      0 ≤ S.proportionalDispatch totalIn v ∧ S.proportionalDispatch totalIn v ≤ S.vintageCap v := by
  intro v hv
  rw [proportionalDispatch_def]
  split_ifs with hZero
  · exact ⟨le_rfl, hCap v hv⟩
  · have hPos : 0 < S.compactCapTotal :=
      lt_of_le_of_ne (S.compactCapTotal_nonneg hCap) (Ne.symm hZero)
    refine ⟨mul_nonneg hInNonneg (div_nonneg (hCap v hv) (le_of_lt hPos)), ?_⟩
    calc totalIn * (S.vintageCap v / S.compactCapTotal)
        = (totalIn / S.compactCapTotal) * S.vintageCap v := by ring
      _ ≤ 1 * S.vintageCap v :=
          mul_le_mul_of_nonneg_right ((div_le_one hPos).mpr hInLe) (hCap v hv)
      _ = S.vintageCap v := one_mul _

/-- For any aggregate input `0 ≤ totalIn ≤ S.compactCapTotal`, summing
`S.proportionalDispatch totalIn` over active vintages recovers `totalIn` exactly. -/
theorem vintageInputTotal_proportionalDispatch (S : VintageConversionSpec) {totalIn : ℝ}
    (hInNonneg : 0 ≤ totalIn) (hInLe : totalIn ≤ S.compactCapTotal) :
    S.vintageInputTotal (S.proportionalDispatch totalIn) = totalIn := by
  rw [vintageInputTotal_def]
  by_cases hZero : S.compactCapTotal = 0
  · have hInZero : totalIn = 0 := le_antisymm (hZero ▸ hInLe) hInNonneg
    rw [hInZero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [proportionalDispatch_def]
    split_ifs
    rfl
  · calc (∑ v ∈ S.activeVintages, S.proportionalDispatch totalIn v)
        = ∑ v ∈ S.activeVintages, (totalIn / S.compactCapTotal) * S.vintageCap v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [proportionalDispatch_def]
          split_ifs
          ring
      _ = (totalIn / S.compactCapTotal) * ∑ v ∈ S.activeVintages, S.vintageCap v := by
          rw [← Finset.mul_sum]
      _ = (totalIn / S.compactCapTotal) * S.compactCapTotal := by
          rw [← compactCapTotal_def]
      _ = totalIn := div_mul_cancel₀ totalIn hZero

/-- Proportional disaggregation preserves total input cost whenever `0 ≤ totalIn` and
`totalIn ≤ S.compactCapTotal`. -/
theorem vintageCost_proportionalDispatch (S : VintageConversionSpec) {totalIn : ℝ}
    (hInNonneg : 0 ≤ totalIn) (hInLe : totalIn ≤ S.compactCapTotal) :
    S.vintageCost (S.proportionalDispatch totalIn) = S.compactCost totalIn := by
  rw [vintageCost_eq_compactCost, S.vintageInputTotal_proportionalDispatch hInNonneg hInLe]

/-- Disaggregation under constant efficiency: any feasible compact dispatch `totalIn` disaggregates
via `S.proportionalDispatch` into a feasible vintage dispatch with identical input and cost. -/
theorem isVintageDispatchFeasible_proportionalDispatch_of_const_eff (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) {totalIn : ℝ}
    (ht : S.IsCompactDispatchFeasible eff totalIn) :
    S.IsVintageDispatchFeasible (S.proportionalDispatch totalIn) := by
  rw [isCompactDispatchFeasible_iff] at ht
  rw [isVintageDispatchFeasible_iff]
  refine ⟨S.proportionalDispatch_bounds hCap ht.1 ht.2.1, ?_⟩
  rw [S.vintageOutput_eq_compactOutput_of_const_eff hEff,
    S.vintageInputTotal_proportionalDispatch ht.1 ht.2.1, compactOutput_def]
  exact ht.2.2

/-- Under constant conversion efficiency across active vintages with non-negative capacities, the
sets of achievable feasible dispatch costs of the vintage and compact models are identical. -/
theorem vintageCost_image_eq_compactCost_image (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) :
    (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) =
      (S.compactCost '' {z | S.IsCompactDispatchFeasible eff z}) := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨S.vintageInputTotal u, S.isCompactDispatchFeasible_of_vintage hEff hu,
      (S.vintageCost_eq_compactCost u).symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hzBounds := (isCompactDispatchFeasible_iff S eff z).mp hz
    exact ⟨S.proportionalDispatch z,
      S.isVintageDispatchFeasible_proportionalDispatch_of_const_eff hCap hEff hz,
      S.vintageCost_proportionalDispatch hzBounds.1 hzBounds.2.1⟩

/-- Under constant conversion efficiency across active vintages with non-negative capacities, the
infimum feasible conversion cost of the vintage model equals that of the compact model. -/
theorem sInf_vintageCost_eq_sInf_compactCost (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) :
    sInf (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) =
      sInf (S.compactCost '' {z | S.IsCompactDispatchFeasible eff z}) := by
  rw [S.vintageCost_image_eq_compactCost_image hCap hEff]

/-- Under constant conversion efficiency, an optimal vintage dispatch aggregates to an optimal
compact dispatch with the same optimal cost. -/
theorem isCompactDispatchOptimal_of_vintage_of_const_eff (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) {u : ℤ → ℝ}
    (hu : S.IsVintageDispatchOptimal u) :
    S.IsCompactDispatchOptimal eff (S.vintageInputTotal u) := by
  rw [isVintageDispatchOptimal_iff] at hu
  rw [isCompactDispatchOptimal_iff]
  refine ⟨S.isCompactDispatchFeasible_of_vintage hEff hu.1, fun z hz ↦ ?_⟩
  have hzBounds := (isCompactDispatchFeasible_iff S eff z).mp hz
  rw [← S.vintageCost_eq_compactCost,
    ← S.vintageCost_proportionalDispatch hzBounds.1 hzBounds.2.1]
  exact hu.2 (S.proportionalDispatch z)
    (S.isVintageDispatchFeasible_proportionalDispatch_of_const_eff hCap hEff hz)

/-- Under constant conversion efficiency, proportional disaggregation maps any optimal compact
dispatch to an optimal vintage dispatch with the same optimal cost. -/
theorem isVintageDispatchOptimal_proportionalDispatch_of_const_eff (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {eff : ℝ}
    (hEff : ∀ v ∈ S.activeVintages, S.vintageEff v = eff) {totalIn : ℝ}
    (ht : S.IsCompactDispatchOptimal eff totalIn) :
    S.IsVintageDispatchOptimal (S.proportionalDispatch totalIn) := by
  rw [isCompactDispatchOptimal_iff] at ht
  rw [isVintageDispatchOptimal_iff]
  have htBounds := (isCompactDispatchFeasible_iff S eff totalIn).mp ht.1
  refine ⟨S.isVintageDispatchFeasible_proportionalDispatch_of_const_eff hCap hEff ht.1,
    fun w hw ↦ ?_⟩
  rw [S.vintageCost_proportionalDispatch htBounds.1 htBounds.2.1,
    S.vintageCost_eq_compactCost]
  exact ht.2 (S.vintageInputTotal w) (S.isCompactDispatchFeasible_of_vintage hEff hw)

/-! ### Technology improvement and conservative early-year efficiency underestimation -/

/-- Monotonicity of conversion efficiency across active commissioning vintages (`v₁ ≤ v₂` implies
`S.vintageEff v₁ ≤ S.vintageEff v₂`), representing technological improvement over time. -/
def IsImprovingEff (S : VintageConversionSpec) : Prop :=
  ∀ v₁ ∈ S.activeVintages, ∀ v₂ ∈ S.activeVintages, v₁ ≤ v₂ → S.vintageEff v₁ ≤ S.vintageEff v₂

@[simp, grind =] theorem isImprovingEff_iff (S : VintageConversionSpec) :
    S.IsImprovingEff ↔ ∀ v₁ ∈ S.activeVintages, ∀ v₂ ∈ S.activeVintages,
      v₁ ≤ v₂ → S.vintageEff v₁ ≤ S.vintageEff v₂ := by
  rfl

/-- Under improving conversion technology, an earliest active commissioning vintage `v₀` provides a
uniform lower bound on the efficiency of every active vintage. -/
theorem vintageEff_earliest_le_of_isImprovingEff (S : VintageConversionSpec)
    (hImp : S.IsImprovingEff) {v₀ : ℤ} (hv₀ : v₀ ∈ S.activeVintages)
    (hEarliest : ∀ v ∈ S.activeVintages, v₀ ≤ v) :
    ∀ v ∈ S.activeVintages, S.vintageEff v₀ ≤ S.vintageEff v := by
  rw [isImprovingEff_iff] at hImp
  intro v hv
  exact hImp v₀ hv₀ v hv (hEarliest v hv)

/-- Output underestimation: applying any lower-bound efficiency `effLow` uniformly across active
vintages underestimates conversion output for every non-negative vintage dispatch `u`. -/
theorem compactOutput_le_vintageOutput_of_le (S : VintageConversionSpec) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v) {u : ℤ → ℝ}
    (hu : ∀ v ∈ S.activeVintages, 0 ≤ u v) :
    compactOutput effLow (S.vintageInputTotal u) ≤ S.vintageOutput u := by
  rw [compactOutput_def, vintageInputTotal_def, vintageOutput_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right (hLow v hv) (hu v hv)

/-- Strict output underestimation: whenever at least one positively dispatched active vintage has
efficiency strictly exceeding `effLow`, uniform compact output strictly underestimates true vintage
output. -/
theorem compactOutput_lt_vintageOutput_of_lt (S : VintageConversionSpec) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v) {u : ℤ → ℝ}
    (hu : ∀ v ∈ S.activeVintages, 0 ≤ u v)
    (hStrict : ∃ v ∈ S.activeVintages, effLow < S.vintageEff v ∧ 0 < u v) :
    compactOutput effLow (S.vintageInputTotal u) < S.vintageOutput u := by
  rw [compactOutput_def, vintageInputTotal_def, vintageOutput_def, Finset.mul_sum]
  rcases hStrict with ⟨v₀, hv₀, hlt, hupos⟩
  exact Finset.sum_lt_sum (fun v hv ↦ mul_le_mul_of_nonneg_right (hLow v hv) (hu v hv))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_right hlt hupos⟩

/-- Conservative inner approximation: under a lower-bound efficiency `effLow ≤ S.vintageEff v`,
every compact-feasible aggregate input `totalIn` disaggregates proportionally into a feasible
vintage dispatch with the same input and cost. -/
theorem isVintageDispatchFeasible_proportionalDispatch_of_le (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v) {totalIn : ℝ}
    (ht : S.IsCompactDispatchFeasible effLow totalIn) :
    S.IsVintageDispatchFeasible (S.proportionalDispatch totalIn) := by
  rw [isCompactDispatchFeasible_iff] at ht
  rw [isVintageDispatchFeasible_iff]
  have hBounds := S.proportionalDispatch_bounds hCap ht.1 ht.2.1
  refine ⟨hBounds, ?_⟩
  have hOutLe := S.compactOutput_le_vintageOutput_of_le hLow fun v hv ↦ (hBounds v hv).1
  rw [S.vintageInputTotal_proportionalDispatch ht.1 ht.2.1, compactOutput_def] at hOutLe
  exact le_trans ht.2.2 hOutLe

/-- Under a lower-bound efficiency `effLow ≤ S.vintageEff v`, the set of achievable compact
dispatch costs is a subset of the achievable vintage dispatch costs. -/
theorem compactCost_image_subset_vintageCost_image_of_le (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v) :
    (S.compactCost '' {z | S.IsCompactDispatchFeasible effLow z}) ⊆
      (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzBounds := (isCompactDispatchFeasible_iff S effLow z).mp hz
  exact ⟨S.proportionalDispatch z,
    S.isVintageDispatchFeasible_proportionalDispatch_of_le hCap hLow hz,
    S.vintageCost_proportionalDispatch hzBounds.1 hzBounds.2.1⟩

/-- Optimal-cost inflation: under a lower-bound efficiency `effLow ≤ S.vintageEff v`, the true
optimal vintage dispatch cost never exceeds the compact optimal cost computed using `effLow`. -/
theorem vintageCost_le_compactCost_of_optimal_of_le (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v)
    {u : ℤ → ℝ} (hu : S.IsVintageDispatchOptimal u)
    {U : ℝ} (hU : S.IsCompactDispatchOptimal effLow U) :
    S.vintageCost u ≤ S.compactCost U := by
  rw [isVintageDispatchOptimal_iff] at hu
  rw [isCompactDispatchOptimal_iff] at hU
  have hUBounds := (isCompactDispatchFeasible_iff S effLow U).mp hU.1
  rw [← S.vintageCost_proportionalDispatch hUBounds.1 hUBounds.2.1]
  exact hu.2 (S.proportionalDispatch U)
    (S.isVintageDispatchFeasible_proportionalDispatch_of_le hCap hLow hU.1)

/-- Infimum optimal-cost inflation: when compact dispatch at lower-bound efficiency `effLow` is
feasible and input unit cost is non-negative, the infimum vintage cost is at most the infimum
compact cost. -/
theorem sInf_vintageCost_le_sInf_compactCost_of_le (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {effLow : ℝ}
    (hLow : ∀ v ∈ S.activeVintages, effLow ≤ S.vintageEff v)
    (hCost : 0 ≤ S.inputUnitCost) (hFeas : ∃ z, S.IsCompactDispatchFeasible effLow z) :
    sInf (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) ≤
      sInf (S.compactCost '' {z | S.IsCompactDispatchFeasible effLow z}) := by
  rcases hFeas with ⟨z, hz⟩
  exact csInf_le_csInf (S.bddBelow_vintageCost_image hCost) ⟨S.compactCost z, z, hz, rfl⟩
    (S.compactCost_image_subset_vintageCost_image_of_le hCap hLow)

/-- Conservative demand shortfall: when required demand exceeds the maximum output estimated under a
non-negative lower-bound efficiency `effLow` (`effLow * S.compactCapTotal < S.outputDemand`) yet is
within actual full-load vintage conversion output, the vintage dispatch problem is feasible (via
full-capacity dispatch `u = S.vintageCap`) whereas the compact approximation is infeasible. -/
theorem conservative_demand_shortfall (S : VintageConversionSpec)
    (hCap : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v) {effLow : ℝ} (hEffLow : 0 ≤ effLow)
    (hShortfall : effLow * S.compactCapTotal < S.outputDemand)
    (hVintageCap : S.outputDemand ≤ ∑ v ∈ S.activeVintages, S.vintageEff v * S.vintageCap v) :
    (∃ u, S.IsVintageDispatchFeasible u) ∧
      ¬ ∃ totalIn, S.IsCompactDispatchFeasible effLow totalIn := by
  refine ⟨⟨S.vintageCap, ?_⟩, ?_⟩
  · rw [isVintageDispatchFeasible_iff, vintageOutput_def]
    exact ⟨fun v hv ↦ ⟨hCap v hv, le_rfl⟩, hVintageCap⟩
  · rintro ⟨totalIn, ht⟩
    rw [isCompactDispatchFeasible_iff] at ht
    have hMaxOut : effLow * totalIn ≤ effLow * S.compactCapTotal :=
      mul_le_mul_of_nonneg_left ht.2.1 hEffLow
    linarith [ht.2.2]

/-! ### Average-efficiency partial-load underestimation and strict cost sub-optimality -/

/-- Capacity-weighted average conversion efficiency across active vintages. -/
noncomputable def capWeightedEff (S : VintageConversionSpec) : ℝ :=
  (∑ v ∈ S.activeVintages, S.vintageEff v * S.vintageCap v) / S.compactCapTotal

theorem capWeightedEff_def (S : VintageConversionSpec) :
    S.capWeightedEff =
      (∑ v ∈ S.activeVintages, S.vintageEff v * S.vintageCap v) / S.compactCapTotal := by
  rfl

/-- Arithmetic-mean conversion efficiency across active vintages. -/
noncomputable def arithMeanEff (S : VintageConversionSpec) : ℝ :=
  (∑ v ∈ S.activeVintages, S.vintageEff v) / (S.activeVintages.card : ℝ)

theorem arithMeanEff_def (S : VintageConversionSpec) :
    S.arithMeanEff = (∑ v ∈ S.activeVintages, S.vintageEff v) / (S.activeVintages.card : ℝ) := by
  rfl

/-- At 100% full-capacity dispatch across all active vintages (`0 < S.compactCapTotal`), compact
output under `S.capWeightedEff` matches full-load vintage output. -/
theorem compactOutput_capWeightedEff_fullLoad (S : VintageConversionSpec)
    (hPos : 0 < S.compactCapTotal) :
    compactOutput S.capWeightedEff S.compactCapTotal = S.vintageOutput S.vintageCap := by
  rw [compactOutput_def, capWeightedEff_def, vintageOutput_def,
    div_mul_cancel₀ _ (ne_of_gt hPos)]

/-- Closed-form optimal compact dispatch: for `0 < eff`, `0 ≤ S.outputDemand`,
`S.outputDemand ≤ eff * S.compactCapTotal`, and `0 ≤ S.inputUnitCost`, aggregate input
`S.outputDemand / eff` is optimal for the compact conversion problem. -/
theorem isCompactDispatchOptimal_div (S : VintageConversionSpec) {eff : ℝ} (hEff : 0 < eff)
    (hDemNonneg : 0 ≤ S.outputDemand) (hDemLe : S.outputDemand ≤ eff * S.compactCapTotal)
    (hCost : 0 ≤ S.inputUnitCost) :
    S.IsCompactDispatchOptimal eff (S.outputDemand / eff) := by
  rw [isCompactDispatchOptimal_iff, isCompactDispatchFeasible_iff]
  have hCapBound : S.outputDemand / eff ≤ S.compactCapTotal :=
    (div_le_iff₀ hEff).mpr (by linarith)
  have hOutEq : eff * (S.outputDemand / eff) = S.outputDemand :=
    mul_div_cancel₀ S.outputDemand (ne_of_gt hEff)
  refine ⟨⟨div_nonneg hDemNonneg (le_of_lt hEff), hCapBound, le_of_eq hOutEq.symm⟩, fun z hz ↦ ?_⟩
  rw [isCompactDispatchFeasible_iff] at hz
  rw [compactCost_def, compactCost_def]
  have hzLower : S.outputDemand / eff ≤ z := (div_le_iff₀ hEff).mpr (by linarith [hz.2.2])
  exact mul_le_mul_of_nonneg_left hzLower hCost

/-- Closed-form infimum compact dispatch cost at positive efficiency `eff`. -/
theorem sInf_compactCost_eq_div (S : VintageConversionSpec) {eff : ℝ} (hEff : 0 < eff)
    (hDemNonneg : 0 ≤ S.outputDemand) (hDemLe : S.outputDemand ≤ eff * S.compactCapTotal)
    (hCost : 0 ≤ S.inputUnitCost) :
    sInf (S.compactCost '' {z | S.IsCompactDispatchFeasible eff z}) =
      S.inputUnitCost * (S.outputDemand / eff) := by
  have hOpt := S.isCompactDispatchOptimal_div hEff hDemNonneg hDemLe hCost
  rw [isCompactDispatchOptimal_iff_isLeast] at hOpt
  rw [hOpt.2.csInf_eq, compactCost_def]

end VintageConversionSpec

/-- Merit-order dispatch assigning input `amount` exclusively to vintage `vBest` and zero to all
other vintages. -/
noncomputable def singleVintageDispatch (vBest : ℤ) (amount : ℝ) (v : ℤ) : ℝ :=
  if v = vBest then amount else 0

theorem singleVintageDispatch_def (vBest : ℤ) (amount : ℝ) (v : ℤ) :
    singleVintageDispatch vBest amount v = if v = vBest then amount else 0 := by
  rfl

@[simp, grind =] theorem singleVintageDispatch_self (vBest : ℤ) (amount : ℝ) :
    singleVintageDispatch vBest amount vBest = amount := by
  rw [singleVintageDispatch_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp, grind =] theorem singleVintageDispatch_of_ne {vBest v : ℤ} (amount : ℝ) (h : v ≠ vBest) :
    singleVintageDispatch vBest amount v = 0 := by
  rw [singleVintageDispatch_def]
  split_ifs with heq
  · exact absurd heq h
  · rfl

namespace VintageConversionSpec

@[simp, grind =] theorem vintageInputTotal_singleVintageDispatch (S : VintageConversionSpec)
    {vBest : ℤ} (hv : vBest ∈ S.activeVintages) (amount : ℝ) :
    S.vintageInputTotal (singleVintageDispatch vBest amount) = amount := by
  rw [vintageInputTotal_def, Finset.sum_eq_single vBest]
  · exact singleVintageDispatch_self vBest amount
  · intro v _ hne
    exact singleVintageDispatch_of_ne amount hne
  · intro hnot
    exact absurd hv hnot

@[simp, grind =] theorem vintageOutput_singleVintageDispatch (S : VintageConversionSpec)
    {vBest : ℤ} (hv : vBest ∈ S.activeVintages) (amount : ℝ) :
    S.vintageOutput (singleVintageDispatch vBest amount) = S.vintageEff vBest * amount := by
  rw [vintageOutput_def, Finset.sum_eq_single vBest]
  · rw [singleVintageDispatch_self]
  · intro v _ hne
    rw [singleVintageDispatch_of_ne amount hne, mul_zero]
  · intro hnot
    exact absurd hv hnot

@[simp, grind =] theorem vintageCost_singleVintageDispatch (S : VintageConversionSpec)
    {vBest : ℤ} (hv : vBest ∈ S.activeVintages) (amount : ℝ) :
    S.vintageCost (singleVintageDispatch vBest amount) = S.inputUnitCost * amount := by
  rw [vintageCost_def, S.vintageInputTotal_singleVintageDispatch hv amount]

/-- Aggregate compact capacity is strictly positive whenever at least one active vintage has
strictly positive capacity and all active vintages have non-negative capacity. -/
theorem compactCapTotal_pos (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {v₀ : ℤ} (hv₀ : v₀ ∈ S.activeVintages) (hCapPos : 0 < S.vintageCap v₀) :
    0 < S.compactCapTotal := by
  rw [compactCapTotal_def]
  exact lt_of_lt_of_le hCapPos (Finset.single_le_sum hCapNonneg hv₀)

/-- Capacity-weighted average efficiency is strictly positive when active capacities and
efficiencies are non-negative and some active vintage has positive capacity and efficiency. -/
theorem capWeightedEff_pos (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    (hEffNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageEff v)
    {v₀ : ℤ} (hv₀ : v₀ ∈ S.activeVintages)
    (hCapPos : 0 < S.vintageCap v₀) (hEffPos : 0 < S.vintageEff v₀) :
    0 < S.capWeightedEff := by
  rw [capWeightedEff_def]
  have hDenPos : 0 < S.compactCapTotal := S.compactCapTotal_pos hCapNonneg hv₀ hCapPos
  have hTermNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageEff v * S.vintageCap v :=
    fun v hv ↦ mul_nonneg (hEffNonneg v hv) (hCapNonneg v hv)
  have hNumPos : 0 < ∑ v ∈ S.activeVintages, S.vintageEff v * S.vintageCap v :=
    lt_of_lt_of_le (mul_pos hEffPos hCapPos) (Finset.single_le_sum hTermNonneg hv₀)
  exact div_pos hNumPos hDenPos

/-- Whenever a lower-efficiency active vintage `vOld` has positive capacity (`0 < S.vintageCap vOld`
and `S.vintageEff vOld < S.vintageEff vNew`), the capacity-weighted average efficiency is strictly
less than the best efficiency `S.vintageEff vNew`. -/
theorem capWeightedEff_lt_best (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {vOld vNew : ℤ} (hvOld : vOld ∈ S.activeVintages) (hCapOld : 0 < S.vintageCap vOld)
    (hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew)
    (hEffLt : S.vintageEff vOld < S.vintageEff vNew) :
    S.capWeightedEff < S.vintageEff vNew := by
  rw [capWeightedEff_def]
  have hDenPos : 0 < S.compactCapTotal := S.compactCapTotal_pos hCapNonneg hvOld hCapOld
  rw [div_lt_iff₀ hDenPos, compactCapTotal_def, Finset.mul_sum]
  exact Finset.sum_lt_sum
    (fun v hv ↦ mul_le_mul_of_nonneg_right (hEffUpper v hv) (hCapNonneg v hv))
    ⟨vOld, hvOld, mul_lt_mul_of_pos_right hEffLt hCapOld⟩

/-- When a higher-efficiency active vintage `vNew` has positive capacity (`0 < S.vintageCap vNew`
and `S.vintageEff vOld < S.vintageEff vNew`), the capacity-weighted average efficiency strictly
exceeds the lowest active efficiency `S.vintageEff vOld`. -/
theorem worst_lt_capWeightedEff (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {vOld vNew : ℤ} (hvNew : vNew ∈ S.activeVintages) (hCapNew : 0 < S.vintageCap vNew)
    (hEffLower : ∀ v ∈ S.activeVintages, S.vintageEff vOld ≤ S.vintageEff v)
    (hEffLt : S.vintageEff vOld < S.vintageEff vNew) :
    S.vintageEff vOld < S.capWeightedEff := by
  rw [capWeightedEff_def]
  have hDenPos : 0 < S.compactCapTotal := S.compactCapTotal_pos hCapNonneg hvNew hCapNew
  rw [lt_div_iff₀ hDenPos, compactCapTotal_def, Finset.mul_sum]
  exact Finset.sum_lt_sum
    (fun v hv ↦ mul_le_mul_of_nonneg_right (hEffLower v hv) (hCapNonneg v hv))
    ⟨vNew, hvNew, mul_lt_mul_of_pos_right hEffLt hCapNew⟩

/-- Arithmetic-mean efficiency is strictly positive when active efficiencies are non-negative and
at least one active vintage has strictly positive efficiency. -/
theorem arithMeanEff_pos (S : VintageConversionSpec)
    (hEffNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageEff v)
    {v₀ : ℤ} (hv₀ : v₀ ∈ S.activeVintages) (hEffPos : 0 < S.vintageEff v₀) :
    0 < S.arithMeanEff := by
  rw [arithMeanEff_def]
  have hCardPos : (0 : ℝ) < (S.activeVintages.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
  have hNumPos : 0 < ∑ v ∈ S.activeVintages, S.vintageEff v :=
    lt_of_lt_of_le hEffPos (Finset.single_le_sum hEffNonneg hv₀)
  exact div_pos hNumPos hCardPos

/-- Whenever an active vintage `vOld` has strictly lower efficiency than `S.vintageEff vNew`, the
arithmetic-mean efficiency across active vintages is strictly less than `S.vintageEff vNew`. -/
theorem arithMeanEff_lt_best (S : VintageConversionSpec)
    {vOld vNew : ℤ} (hvOld : vOld ∈ S.activeVintages)
    (hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew)
    (hEffLt : S.vintageEff vOld < S.vintageEff vNew) :
    S.arithMeanEff < S.vintageEff vNew := by
  rw [arithMeanEff_def]
  have hCardPos : (0 : ℝ) < (S.activeVintages.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨vOld, hvOld⟩)
  rw [div_lt_iff₀ hCardPos]
  have hConstSum : (∑ _v ∈ S.activeVintages, S.vintageEff vNew) =
      S.vintageEff vNew * (S.activeVintages.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hConstSum]
  exact Finset.sum_lt_sum hEffUpper ⟨vOld, hvOld, hEffLt⟩

/-- Merit-order partial-load optimality: when output demand can be met within the capacity of a
highest-efficiency active vintage `vNew`, dispatching exclusively `vNew` at input
`S.outputDemand / S.vintageEff vNew` is globally optimal for the vintage conversion problem. -/
theorem isVintageDispatchOptimal_singleVintageDispatch (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {vNew : ℤ} (hvNew : vNew ∈ S.activeVintages)
    (hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew)
    (hEffNewPos : 0 < S.vintageEff vNew)
    (hDemNonneg : 0 ≤ S.outputDemand)
    (hDemCap : S.outputDemand ≤ S.vintageEff vNew * S.vintageCap vNew)
    (hCostNonneg : 0 ≤ S.inputUnitCost) :
    S.IsVintageDispatchOptimal
      (singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew)) := by
  rw [isVintageDispatchOptimal_iff, isVintageDispatchFeasible_iff]
  have hInNonneg : 0 ≤ S.outputDemand / S.vintageEff vNew :=
    div_nonneg hDemNonneg (le_of_lt hEffNewPos)
  have hInCap : S.outputDemand / S.vintageEff vNew ≤ S.vintageCap vNew :=
    (div_le_iff₀ hEffNewPos).mpr (by linarith)
  refine ⟨⟨fun v hv ↦ ?_, ?_⟩, fun w hw ↦ ?_⟩
  · by_cases hveq : v = vNew
    · subst hveq
      rw [singleVintageDispatch_self]
      exact ⟨hInNonneg, hInCap⟩
    · rw [singleVintageDispatch_of_ne _ hveq]
      exact ⟨le_rfl, hCapNonneg v hv⟩
  · rw [S.vintageOutput_singleVintageDispatch hvNew,
      mul_div_cancel₀ S.outputDemand (ne_of_gt hEffNewPos)]
  · rw [isVintageDispatchFeasible_iff] at hw
    rw [S.vintageCost_singleVintageDispatch hvNew, vintageCost_def]
    have hOutBound : S.vintageOutput w ≤ S.vintageEff vNew * S.vintageInputTotal w := by
      rw [vintageOutput_def, vintageInputTotal_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_right (hEffUpper v hv) (hw.1 v hv).1
    have hInputBound : S.outputDemand / S.vintageEff vNew ≤ S.vintageInputTotal w :=
      (div_le_iff₀ hEffNewPos).mpr (by linarith [hw.2])
    exact mul_le_mul_of_nonneg_left hInputBound hCostNonneg

/-- Closed-form infimum vintage dispatch cost under partial-load merit-order dispatch on `vNew`. -/
theorem sInf_vintageCost_eq_singleVintageDispatch (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {vNew : ℤ} (hvNew : vNew ∈ S.activeVintages)
    (hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew)
    (hEffNewPos : 0 < S.vintageEff vNew)
    (hDemNonneg : 0 ≤ S.outputDemand)
    (hDemCap : S.outputDemand ≤ S.vintageEff vNew * S.vintageCap vNew)
    (hCostNonneg : 0 ≤ S.inputUnitCost) :
    sInf (S.vintageCost '' {u | S.IsVintageDispatchFeasible u}) =
      S.inputUnitCost * (S.outputDemand / S.vintageEff vNew) := by
  have hOpt := S.isVintageDispatchOptimal_singleVintageDispatch hCapNonneg hvNew hEffUpper
    hEffNewPos hDemNonneg hDemCap hCostNonneg
  rw [isVintageDispatchOptimal_iff_isLeast] at hOpt
  rw [hOpt.2.csInf_eq, S.vintageCost_singleVintageDispatch hvNew]

/-- Strict partial-load output underestimation: for positive demand `0 < S.outputDemand`, any
uniform compact efficiency `eff < S.vintageEff vNew` strictly underestimates the conversion output
of optimal merit-order dispatch on `vNew`. -/
theorem compactOutput_lt_vintageOutput_singleVintageDispatch (S : VintageConversionSpec)
    {vNew : ℤ} (hvNew : vNew ∈ S.activeVintages) (hEffNewPos : 0 < S.vintageEff vNew)
    (hDemPos : 0 < S.outputDemand) {eff : ℝ} (hEffLt : eff < S.vintageEff vNew) :
    compactOutput eff
        (S.vintageInputTotal (singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew))) <
      S.vintageOutput (singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew)) := by
  rw [compactOutput_def, S.vintageInputTotal_singleVintageDispatch hvNew,
    S.vintageOutput_singleVintageDispatch hvNew]
  exact mul_lt_mul_of_pos_right hEffLt (div_pos hDemPos hEffNewPos)

/-- Both capacity-weighted and arithmetic-mean efficiencies strictly underestimate conversion output
under partial-load merit-order dispatch when active vintages have heterogeneous efficiencies. -/
theorem avgEff_strict_output_underestimation (S : VintageConversionSpec)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    {vOld vNew : ℤ} (hvOld : vOld ∈ S.activeVintages) (hvNew : vNew ∈ S.activeVintages)
    (hCapOld : 0 < S.vintageCap vOld)
    (hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew)
    (hEffOldPos : 0 < S.vintageEff vOld) (hEffLt : S.vintageEff vOld < S.vintageEff vNew)
    (hDemPos : 0 < S.outputDemand) :
    let uBest := singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew)
    compactOutput S.capWeightedEff (S.vintageInputTotal uBest) < S.vintageOutput uBest ∧
      compactOutput S.arithMeanEff (S.vintageInputTotal uBest) < S.vintageOutput uBest := by
  have hEffNewPos : 0 < S.vintageEff vNew := lt_trans hEffOldPos hEffLt
  exact ⟨S.compactOutput_lt_vintageOutput_singleVintageDispatch hvNew hEffNewPos hDemPos
      (S.capWeightedEff_lt_best hCapNonneg hvOld hCapOld hEffUpper hEffLt),
    S.compactOutput_lt_vintageOutput_singleVintageDispatch hvNew hEffNewPos hDemPos
      (S.arithMeanEff_lt_best hvOld hEffUpper hEffLt)⟩

/-- Strict cost sub-optimality: for positive demand and positive input unit cost, every feasible
compact dispatch under any uniform efficiency `0 < eff < S.vintageEff vNew` incurs strictly higher
cost than merit-order vintage dispatch on `vNew`. -/
theorem vintageCost_singleVintageDispatch_lt (S : VintageConversionSpec)
    {vNew : ℤ} (hvNew : vNew ∈ S.activeVintages)
    (hDemPos : 0 < S.outputDemand) (hCostPos : 0 < S.inputUnitCost)
    {eff : ℝ} (hEffPos : 0 < eff) (hEffLt : eff < S.vintageEff vNew)
    {totalIn : ℝ} (ht : S.IsCompactDispatchFeasible eff totalIn) :
    S.vintageCost (singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew)) <
      S.compactCost totalIn := by
  rw [isCompactDispatchFeasible_iff] at ht
  rw [S.vintageCost_singleVintageDispatch hvNew, compactCost_def]
  have hDivLt : S.outputDemand / S.vintageEff vNew < S.outputDemand / eff :=
    div_lt_div_of_pos_left hDemPos hEffPos hEffLt
  have hDivLe : S.outputDemand / eff ≤ totalIn :=
    (div_le_iff₀ hEffPos).mpr (by linarith [ht.2.2])
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hDivLt hDivLe) hCostPos

/-- Combined partial-load sub-optimality summary for heterogeneous conversion vintages: positivity
and strict sub-maximal bounds for `capWeightedEff` and `arithMeanEff`, global optimality of
merit-order vintage dispatch on `vNew`, and strict cost inflation under `capWeightedEff`,
`arithMeanEff`, and `S.vintageEff vOld`. -/
theorem heterogeneous_partialLoad_suboptimality (S : VintageConversionSpec)
    {vOld vNew : ℤ} (hvOld : vOld ∈ S.activeVintages) (hvNew : vNew ∈ S.activeVintages)
    (hCapNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageCap v)
    (hCapOld : 0 < S.vintageCap vOld) (hCapNew : 0 < S.vintageCap vNew)
    (hEffBounds : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageEff v ∧ S.vintageEff v ≤ S.vintageEff vNew)
    (hEffOldPos : 0 < S.vintageEff vOld) (hEffLt : S.vintageEff vOld < S.vintageEff vNew)
    (hDemPos : 0 < S.outputDemand)
    (hDemCap : S.outputDemand ≤ S.vintageEff vNew * S.vintageCap vNew)
    (hCostPos : 0 < S.inputUnitCost) :
    let uBest := singleVintageDispatch vNew (S.outputDemand / S.vintageEff vNew)
    0 < S.compactCapTotal ∧
      0 < S.capWeightedEff ∧ S.capWeightedEff < S.vintageEff vNew ∧
      0 < S.arithMeanEff ∧ S.arithMeanEff < S.vintageEff vNew ∧
      S.IsVintageDispatchOptimal uBest ∧
      (∀ z, S.IsCompactDispatchFeasible S.capWeightedEff z →
        S.vintageCost uBest < S.compactCost z) ∧
      (∀ z, S.IsCompactDispatchFeasible S.arithMeanEff z →
        S.vintageCost uBest < S.compactCost z) ∧
      (∀ z, S.IsCompactDispatchFeasible (S.vintageEff vOld) z →
        S.vintageCost uBest < S.compactCost z) := by
  have hEffNonneg : ∀ v ∈ S.activeVintages, 0 ≤ S.vintageEff v := fun v hv ↦ (hEffBounds v hv).1
  have hEffUpper : ∀ v ∈ S.activeVintages, S.vintageEff v ≤ S.vintageEff vNew :=
    fun v hv ↦ (hEffBounds v hv).2
  have hEffNewPos : 0 < S.vintageEff vNew := lt_trans hEffOldPos hEffLt
  have hCapTotPos : 0 < S.compactCapTotal := S.compactCapTotal_pos hCapNonneg hvNew hCapNew
  have hCapWPos : 0 < S.capWeightedEff :=
    S.capWeightedEff_pos hCapNonneg hEffNonneg hvNew hCapNew hEffNewPos
  have hCapWLt : S.capWeightedEff < S.vintageEff vNew :=
    S.capWeightedEff_lt_best hCapNonneg hvOld hCapOld hEffUpper hEffLt
  have hArithPos : 0 < S.arithMeanEff := S.arithMeanEff_pos hEffNonneg hvOld hEffOldPos
  have hArithLt : S.arithMeanEff < S.vintageEff vNew :=
    S.arithMeanEff_lt_best hvOld hEffUpper hEffLt
  refine ⟨hCapTotPos, hCapWPos, hCapWLt, hArithPos, hArithLt,
    S.isVintageDispatchOptimal_singleVintageDispatch hCapNonneg hvNew hEffUpper hEffNewPos
      (le_of_lt hDemPos) hDemCap (le_of_lt hCostPos),
    fun z hz ↦ S.vintageCost_singleVintageDispatch_lt hvNew hDemPos hCostPos
      hCapWPos hCapWLt hz,
    fun z hz ↦ S.vintageCost_singleVintageDispatch_lt hvNew hDemPos hCostPos
      hArithPos hArithLt hz,
    fun z hz ↦ S.vintageCost_singleVintageDispatch_lt hvNew hDemPos hCostPos
      hEffOldPos hEffLt hz⟩

end VintageConversionSpec

/-! ### Concrete two-vintage electrolyzer benchmark (`2030` and `2040`) -/

/-- Benchmark two-vintage electrolyzer conversion specification (`2030` at `3 / 5` efficiency and
`2040` at `4 / 5` efficiency, `100` MW input capacity per vintage, `50` EUR/MWh electricity input
price, and `60` MW hydrogen output demand). -/
noncomputable def electrolyzer2030to2040 : VintageConversionSpec where
  activeVintages := {2030, 2040}
  vintageCap := fun _ ↦ 100
  vintageEff := fun v ↦ if v ≤ 2030 then 3 / 5 else 4 / 5
  inputUnitCost := 50
  outputDemand := 60

theorem electrolyzer2030to2040_def :
    electrolyzer2030to2040 =
      { activeVintages := {2030, 2040}
        vintageCap := fun _ ↦ 100
        vintageEff := fun v ↦ if v ≤ 2030 then 3 / 5 else 4 / 5
        inputUnitCost := 50
        outputDemand := 60 } := by
  rfl

@[simp, grind =] theorem electrolyzer2030to2040_activeVintages :
    electrolyzer2030to2040.activeVintages = {2030, 2040} := by
  rfl

@[simp, grind =] theorem electrolyzer2030to2040_vintageCap (v : ℤ) :
    electrolyzer2030to2040.vintageCap v = 100 := by
  rfl

@[simp, grind =] theorem electrolyzer2030to2040_vintageEff (v : ℤ) :
    electrolyzer2030to2040.vintageEff v = if v ≤ 2030 then 3 / 5 else 4 / 5 := by
  rfl

@[simp, grind =] theorem electrolyzer2030to2040_inputUnitCost :
    electrolyzer2030to2040.inputUnitCost = 50 := by
  rfl

@[simp, grind =] theorem electrolyzer2030to2040_outputDemand :
    electrolyzer2030to2040.outputDemand = 60 := by
  rfl

/-- Aggregate input capacity of `electrolyzer2030to2040` across `2030` and `2040` is `200`. -/
theorem electrolyzer2030to2040_compactCapTotal :
    electrolyzer2030to2040.compactCapTotal = 200 := by
  rw [VintageConversionSpec.compactCapTotal_def, electrolyzer2030to2040_activeVintages,
    Finset.sum_pair (by decide : (2030 : ℤ) ≠ 2040)]
  norm_num

/-- `electrolyzer2030to2040` exhibits improving conversion efficiency from `2030` (`3 / 5`) to
`2040` (`4 / 5`). -/
theorem electrolyzer2030to2040_isImprovingEff : electrolyzer2030to2040.IsImprovingEff := by
  rw [VintageConversionSpec.isImprovingEff_iff]
  intro v₁ _ v₂ _ hle
  simp only [electrolyzer2030to2040_vintageEff]
  split_ifs with h₁ h₂
  · norm_num
  · norm_num
  · omega
  · norm_num

/-- Capacity-weighted average efficiency of `electrolyzer2030to2040` equals `7 / 10`. -/
theorem electrolyzer2030to2040_capWeightedEff :
    electrolyzer2030to2040.capWeightedEff = 7 / 10 := by
  rw [VintageConversionSpec.capWeightedEff_def, electrolyzer2030to2040_compactCapTotal,
    electrolyzer2030to2040_activeVintages, Finset.sum_pair (by decide : (2030 : ℤ) ≠ 2040)]
  norm_num

/-- Arithmetic-mean efficiency of `electrolyzer2030to2040` equals `7 / 10`. -/
theorem electrolyzer2030to2040_arithMeanEff :
    electrolyzer2030to2040.arithMeanEff = 7 / 10 := by
  rw [VintageConversionSpec.arithMeanEff_def, electrolyzer2030to2040_activeVintages,
    Finset.sum_pair (by decide : (2030 : ℤ) ≠ 2040),
    Finset.card_pair (by decide : (2030 : ℤ) ≠ 2040)]
  norm_num

/-- Merit-order dispatch of `75` MW on the `2040` electrolyzer vintage is globally optimal for
`electrolyzer2030to2040`, achieving optimal cost `3750`. -/
theorem electrolyzer2030to2040_isVintageDispatchOptimal :
    electrolyzer2030to2040.IsVintageDispatchOptimal (singleVintageDispatch 2040 75) ∧
      electrolyzer2030to2040.vintageCost (singleVintageDispatch 2040 75) = 3750 := by
  have hv2040 : (2040 : ℤ) ∈ electrolyzer2030to2040.activeVintages := by decide
  have hDiv :
      electrolyzer2030to2040.outputDemand / electrolyzer2030to2040.vintageEff 2040 = 75 := by
    norm_num
  refine ⟨hDiv ▸ electrolyzer2030to2040.isVintageDispatchOptimal_singleVintageDispatch
    (fun _ _ ↦ by norm_num) hv2040 (fun v _ ↦ ?_) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  · simp only [electrolyzer2030to2040_vintageEff]
    split_ifs <;> norm_num at *
  · rw [electrolyzer2030to2040.vintageCost_singleVintageDispatch hv2040]
    norm_num

/-- Infimum feasible vintage conversion cost of `electrolyzer2030to2040` equals `3750`. -/
theorem electrolyzer2030to2040_sInf_vintageCost :
    sInf (electrolyzer2030to2040.vintageCost ''
      {u | electrolyzer2030to2040.IsVintageDispatchFeasible u}) = 3750 := by
  have hOpt := electrolyzer2030to2040_isVintageDispatchOptimal
  rw [VintageConversionSpec.isVintageDispatchOptimal_iff_isLeast] at hOpt
  rw [hOpt.1.2.csInf_eq, hOpt.2]

/-- Under the average efficiency `7 / 10`, optimal compact dispatch of `electrolyzer2030to2040`
consumes `600 / 7` MW of input and incurs cost `30000 / 7`. -/
theorem electrolyzer2030to2040_isCompactDispatchOptimal_avg :
    electrolyzer2030to2040.IsCompactDispatchOptimal (7 / 10) (600 / 7) ∧
      electrolyzer2030to2040.compactCost (600 / 7) = 30000 / 7 := by
  have hDiv : electrolyzer2030to2040.outputDemand / (7 / 10 : ℝ) = 600 / 7 := by norm_num
  refine ⟨hDiv ▸ electrolyzer2030to2040.isCompactDispatchOptimal_div (by norm_num) (by norm_num)
    (by rw [electrolyzer2030to2040_compactCapTotal]; norm_num) (by norm_num), ?_⟩
  rw [VintageConversionSpec.compactCost_def]
  norm_num

/-- Infimum feasible compact conversion cost of `electrolyzer2030to2040` at average efficiency
`7 / 10` equals `30000 / 7`. -/
theorem electrolyzer2030to2040_sInf_compactCost_avg :
    sInf (electrolyzer2030to2040.compactCost ''
      {z | electrolyzer2030to2040.IsCompactDispatchFeasible (7 / 10) z}) = 30000 / 7 := by
  rw [electrolyzer2030to2040.sInf_compactCost_eq_div (by norm_num) (by norm_num)
    (by rw [electrolyzer2030to2040_compactCapTotal]; norm_num) (by norm_num)]
  norm_num

/-- Under the early-year (`2030`) efficiency `3 / 5`, optimal compact dispatch of
`electrolyzer2030to2040` consumes `100` MW of input and incurs cost `5000`. -/
theorem electrolyzer2030to2040_isCompactDispatchOptimal_early :
    electrolyzer2030to2040.IsCompactDispatchOptimal (3 / 5) 100 ∧
      electrolyzer2030to2040.compactCost 100 = 5000 := by
  have hDiv : electrolyzer2030to2040.outputDemand / (3 / 5 : ℝ) = 100 := by norm_num
  refine ⟨hDiv ▸ electrolyzer2030to2040.isCompactDispatchOptimal_div (by norm_num) (by norm_num)
    (by rw [electrolyzer2030to2040_compactCapTotal]; norm_num) (by norm_num), ?_⟩
  rw [VintageConversionSpec.compactCost_def]
  norm_num

/-- Infimum feasible compact conversion cost of `electrolyzer2030to2040` at early-year efficiency
`3 / 5` equals `5000`. -/
theorem electrolyzer2030to2040_sInf_compactCost_early :
    sInf (electrolyzer2030to2040.compactCost ''
      {z | electrolyzer2030to2040.IsCompactDispatchFeasible (3 / 5) z}) = 5000 := by
  rw [electrolyzer2030to2040.sInf_compactCost_eq_div (by norm_num) (by norm_num)
    (by rw [electrolyzer2030to2040_compactCapTotal]; norm_num) (by norm_num)]
  norm_num

/-- Strict numerical ordering of the exact vintage optimal cost (`3750`), average-efficiency compact
optimal cost (`30000 / 7`), and early-efficiency compact optimal cost (`5000`). -/
private theorem electrolyzer2030to2040_cost_strict_ordering :
    (3750 : ℝ) < 30000 / 7 ∧ (30000 : ℝ) / 7 < 5000 := by
  norm_num

/-- Strict hierarchy of infimum dispatch costs on `electrolyzer2030to2040`: exact vintage dispatch
is strictly cheaper than compact dispatch under capacity-weighted average efficiency, which in turn
is strictly cheaper than compact dispatch under early-year (`2030`) efficiency. -/
theorem electrolyzer2030to2040_optimalCost_strict_hierarchy :
    sInf (electrolyzer2030to2040.vintageCost ''
        {u | electrolyzer2030to2040.IsVintageDispatchFeasible u}) <
      sInf (electrolyzer2030to2040.compactCost ''
        {z | electrolyzer2030to2040.IsCompactDispatchFeasible
          electrolyzer2030to2040.capWeightedEff z}) ∧
      sInf (electrolyzer2030to2040.compactCost ''
        {z | electrolyzer2030to2040.IsCompactDispatchFeasible
          electrolyzer2030to2040.capWeightedEff z}) <
      sInf (electrolyzer2030to2040.compactCost ''
        {z | electrolyzer2030to2040.IsCompactDispatchFeasible
          (electrolyzer2030to2040.vintageEff 2030) z}) := by
  have hEarlyEff : electrolyzer2030to2040.vintageEff 2030 = 3 / 5 := by norm_num
  rw [electrolyzer2030to2040_capWeightedEff, hEarlyEff,
    electrolyzer2030to2040_sInf_vintageCost,
    electrolyzer2030to2040_sInf_compactCost_avg,
    electrolyzer2030to2040_sInf_compactCost_early]
  exact electrolyzer2030to2040_cost_strict_ordering

/-- High-demand (`130` MW) variant of the two-vintage electrolyzer benchmark demonstrating
conservative demand shortfall: exact vintage dispatch is feasible (`140` MW max output), whereas
compact dispatch under early-year efficiency (`3 / 5`, `120` MW max output) is infeasible. -/
noncomputable def electrolyzerHighDemand2030to2040 : VintageConversionSpec :=
  { electrolyzer2030to2040 with outputDemand := 130 }

theorem electrolyzerHighDemand2030to2040_def :
    electrolyzerHighDemand2030to2040 = { electrolyzer2030to2040 with outputDemand := 130 } := by
  rfl

/-- Concrete conservative demand shortfall on `electrolyzerHighDemand2030to2040` under early-year
(`2030`) efficiency `3 / 5`. -/
theorem electrolyzerHighDemand2030to2040_shortfall :
    (∃ u, electrolyzerHighDemand2030to2040.IsVintageDispatchFeasible u) ∧
      ¬ ∃ totalIn, electrolyzerHighDemand2030to2040.IsCompactDispatchFeasible (3 / 5) totalIn := by
  have hCapTot : electrolyzerHighDemand2030to2040.compactCapTotal = 200 := by
    rw [VintageConversionSpec.compactCapTotal_def, electrolyzerHighDemand2030to2040_def,
      electrolyzer2030to2040_activeVintages, Finset.sum_pair (by decide : (2030 : ℤ) ≠ 2040)]
    norm_num
  apply electrolyzerHighDemand2030to2040.conservative_demand_shortfall
  · intro _ _
    rw [electrolyzerHighDemand2030to2040_def]
    norm_num
  · norm_num
  · rw [hCapTot, electrolyzerHighDemand2030to2040_def]
    norm_num
  · rw [electrolyzerHighDemand2030to2040_def, electrolyzer2030to2040_activeVintages,
      Finset.sum_pair (by decide : (2030 : ℤ) ≠ 2040)]
    norm_num

end Papers.arxiv_2505_00379
