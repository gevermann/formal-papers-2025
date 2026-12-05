module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin,
   "Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint
   Dispatch of Cascaded Hydropower and Renewables", arXiv:2510.11998,
   https://arxiv.org/abs/2510.11998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11998.FullScaleMPC
public import PaperLib.Optimization.StochasticProgramming.TemporalAggregation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporally Aggregated Centralized Stochastic MPC and Proposition 1

Formalizes the temporally aggregated centralized stochastic MIQP dispatch model
(`arXiv:2510.11998`, Section 2.3) and proves Proposition 1: under chronological clustering
(`IsChronologicalPartition`) with
singleton boundary clusters (`HasSingletonEndpoints`), every feasible full-scale solution maps
to a feasible aggregated solution with no larger expected tracking objective, yielding
`tsaOptVal d C ≤ fullScaleOptVal d` under standard Lean axioms.

## Main declarations & source correspondence

Corresponds to `cas-sc-template.tex`:
- **Variables & cluster means**: `AggregatedScenarioDecision`, `AggregatedDecision`,
  `clusterRefMean`, `clusterExtInflowMean`, `clusterWindFactorMean`, `clusterSolarFactorMean`.
- **Constraints (`\label{eq:TSA_cen_sto_water_level}`–`\label{eq:TSA_cen_sto_binary_lim}`)**:
  `IsTsaWaterLevelDyn`, `IsTsaWaterLevelBoundary`, `IsTsaInflow`, `IsTsaOutflow`,
  `IsTsaRamping`, `IsTsaOperationalBounds`, `IsTsaHead`, `IsTsaMcCormick`,
  `IsTsaVRESAndBalance`, `IsTsaBinaryAverage`, `IsTsaScenarioFeasible`,
  `IsTsaNonAnticipative`, `IsTsaFeasible`, `tsaFeasibleSet`.
- **Objective**: `tsaScenarioObj`, `tsaObj`, `tsaOptVal`,
  `tsaScenarioObj_nonneg`, `tsaObj_nonneg`, `bddBelow_tsaObj_image`, `tsaOptVal_le_of_feasible`.
- **Aggregation maps (`\label{prop_agg_vars1}`–`\label{prop_agg_vars11}`)**:
  `aggregateScenarioDecision`, `aggregateDecision` (repaired via `Optimization.clusterMaxIdx`),
  and `aggregateScenarioDecisionMin`, `aggregateDecisionMin` (verbatim `\min_{k \in K_r}`).
- **Proposition 1**: `pos_clusters_of_chronologicalPartition`,
  `isTsaScenarioFeasible_aggregateScenarioDecision`, `proposition_main_result`,
  `tsaOptVal_le_fullScaleOptVal`.

## Formalization Notes

`\label{prop_agg_vars9}` and `\label{prop_agg_vars11}` use `\min_{k \in K_r}`, violating
`\label{eq:TSA_cen_sto_water_level}` on non-singleton interior clusters (`aggregateDecisionMin`);
replacing `\min_{k \in K_r}` by `Optimization.clusterMaxIdx` repairs Proposition 1. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization

/-! ### 1. Aggregated decision variables and cluster-mean parameters -/

section AggregatedVariables

/-- Scenario-local decision variables of the temporally aggregated model for scenario `\omega`
over `N` plants and `R` representative clusters. -/
@[ext]
structure AggregatedScenarioDecision (N R : ℕ) where
  /-- Aggregated total hybrid system power output `\bar{p}_{\omega,t+r|t}` (MW). -/
  p : Fin R → ℝ
  /-- Aggregated hydropower output `\bar{p}^{\mathrm{h}}_{n,\omega,t+r|t}` (MW). -/
  pH : Fin N → Fin R → ℝ
  /-- Aggregated wind power output `\bar{p}^{\mathrm{w}}_{\omega,t+r|t}` (MW). -/
  pW : Fin R → ℝ
  /-- Aggregated solar PV power output `\bar{p}^{\mathrm{s}}_{\omega,t+r|t}` (MW). -/
  pS : Fin R → ℝ
  /-- Representative reservoir forebay water level `\bar{l}_{n,\omega,t+r|t}` (m). -/
  l : Fin N → Fin R → ℝ
  /-- Aggregated total reservoir inflow `\bar{q}^{\mathrm{in}}_{n,\omega,t+r|t}` (m³/s). -/
  qIn : Fin N → Fin R → ℝ
  /-- Aggregated total reservoir outflow `\bar{q}^{\mathrm{out}}_{n,\omega,t+r|t}` (m³/s). -/
  qOut : Fin N → Fin R → ℝ
  /-- Aggregated turbine discharge `\bar{q}^{\mathrm{tr}}_{n,\omega,t+r|t}` (m³/s). -/
  qTr : Fin N → Fin R → ℝ
  /-- Aggregated barrage discharge `\bar{q}^{\mathrm{br}}_{n,\omega,t+r|t}` (m³/s). -/
  qBr : Fin N → Fin R → ℝ
  /-- Representative net hydraulic head `\bar{h}_{n,\omega,t+r|t}` (m). -/
  h : Fin N → Fin R → ℝ
  /-- Aggregated turbine commitment fraction `\bar{b}_{n,\omega,t+r|t}`. -/
  b : Fin N → Fin R → ℝ

/-- Complete decision vector `\boldsymbol{\bar{z}}` of the temporally aggregated centralized
stochastic MPC model, bundling first-stage decisions with scenario trajectories. -/
@[ext]
structure AggregatedDecision (N Ω R : ℕ) where
  /-- First-stage hydropower control action `\boldsymbol{\bar{u}}^{\mathrm{h}}_{n,t|t}` at
  `r = 0`. -/
  uH : Fin N → ℝ × ℝ
  /-- First-stage vRES control action `\boldsymbol{\bar{u}}^{\mathrm{vRES}}_{t|t}` at `r = 0`. -/
  uVRES : ℝ × ℝ
  /-- Second-stage aggregated scenario trajectories indexed by `\omega ∈ Fin Ω`. -/
  scen : Fin Ω → AggregatedScenarioDecision N R

variable {N Ω K R : ℕ}

/-- Cluster mean of the reference power signal `P^{\mathrm{ref}}_{t+k}` over `C r`. -/
noncomputable def clusterRefMean (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (r : Fin R) : ℝ :=
  (∑ k ∈ C r, d.powerRef k) / ((C r).card : ℝ)
lemma clusterRefMean_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    clusterRefMean d C = fun r ↦ (∑ k ∈ C r, d.powerRef k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma clusterRefMean_apply (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (r : Fin R) :
    clusterRefMean d C r = (∑ k ∈ C r, d.powerRef k) / ((C r).card : ℝ) := by rfl

/-- Cluster mean of the forecast external inflow `\hat{Q}^{\mathrm{ext}}_{n,\omega,t+k}`
over `C r`. -/
noncomputable def clusterExtInflowMean (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (n : Fin N) (ω : Fin Ω) (r : Fin R) : ℝ :=
  (∑ k ∈ C r, d.extInflow n ω k) / ((C r).card : ℝ)
lemma clusterExtInflowMean_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    clusterExtInflowMean d C =
      fun n ω r ↦ (∑ k ∈ C r, d.extInflow n ω k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma clusterExtInflowMean_apply (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (n : Fin N) (ω : Fin Ω) (r : Fin R) :
    clusterExtInflowMean d C n ω r = (∑ k ∈ C r, d.extInflow n ω k) / ((C r).card : ℝ) := by rfl

/-- Cluster mean of the forecast wind capacity factor `\hat{F}^{\mathrm{W}}_{\omega,t+k}`
over `C r`. -/
noncomputable def clusterWindFactorMean (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (r : Fin R) : ℝ :=
  (∑ k ∈ C r, d.windFactor ω k) / ((C r).card : ℝ)
lemma clusterWindFactorMean_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    clusterWindFactorMean d C =
      fun ω r ↦ (∑ k ∈ C r, d.windFactor ω k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma clusterWindFactorMean_apply (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (ω : Fin Ω) (r : Fin R) :
    clusterWindFactorMean d C ω r = (∑ k ∈ C r, d.windFactor ω k) / ((C r).card : ℝ) := by rfl

/-- Cluster mean of the forecast solar capacity factor `\hat{F}^{\mathrm{S}}_{\omega,t+k}`
over `C r`. -/
noncomputable def clusterSolarFactorMean (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (r : Fin R) : ℝ :=
  (∑ k ∈ C r, d.solarFactor ω k) / ((C r).card : ℝ)
lemma clusterSolarFactorMean_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    clusterSolarFactorMean d C =
      fun ω r ↦ (∑ k ∈ C r, d.solarFactor ω k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma clusterSolarFactorMean_apply (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (ω : Fin Ω) (r : Fin R) :
    clusterSolarFactorMean d C ω r = (∑ k ∈ C r, d.solarFactor ω k) / ((C r).card : ℝ) := by rfl

end AggregatedVariables

/-! ### 2. Temporally aggregated constraints and feasible set -/

section TsaConstraints

variable {N Ω K R : ℕ}

/-- Temporally aggregated reservoir water-level dynamics
for `r ∈ R \ \{0\}`. -/
def IsTsaWaterLevelDyn (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), 0 < r.1 →
    s.l n r = s.l n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ +
      ((C r).card : ℝ) * d.delta * (s.qIn n r - s.qOut n r) / (d.plants n).surfaceArea
lemma isTsaWaterLevelDyn_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : IsTsaWaterLevelDyn d C s =
      (∀ (n : Fin N) (r : Fin R), 0 < r.1 → s.l n r =
        s.l n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ + ((C r).card : ℝ) *
          d.delta * (s.qIn n r - s.qOut n r) / (d.plants n).surfaceArea) := by rfl

/-- Temporally aggregated initial and terminal water-level boundary conditions. -/
def IsTsaWaterLevelBoundary (d : CascadeDispatch N Ω K)
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (hr : 0 < R) (n : Fin N), s.l n ⟨0, hr⟩ = (d.plants n).initLevel ∧
    s.l n ⟨R - 1, Nat.sub_lt hr Nat.one_pos⟩ = (d.plants n).initLevel
lemma isTsaWaterLevelBoundary_def (d : CascadeDispatch N Ω K)
    (s : AggregatedScenarioDecision N R) : IsTsaWaterLevelBoundary d s =
      (∀ (hr : 0 < R) (n : Fin N), s.l n ⟨0, hr⟩ = (d.plants n).initLevel ∧
        s.l n ⟨R - 1, Nat.sub_lt hr Nat.one_pos⟩ = (d.plants n).initLevel) := by rfl

/-- Temporally aggregated cascaded inflow balance. -/
def IsTsaInflow (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) (ω : Fin Ω)
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), (0 < n.1 → s.qIn n r =
      s.qBr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ r +
      s.qTr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ r +
      clusterExtInflowMean d C n ω r) ∧
    (n.1 = 0 → s.qIn n r = clusterExtInflowMean d C n ω r)
lemma isTsaInflow_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) (ω : Fin Ω)
    (s : AggregatedScenarioDecision N R) : IsTsaInflow d C ω s =
      (∀ (n : Fin N) (r : Fin R), (0 < n.1 → s.qIn n r =
          s.qBr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ r +
          s.qTr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ r +
          clusterExtInflowMean d C n ω r) ∧
        (n.1 = 0 → s.qIn n r = clusterExtInflowMean d C n ω r)) := by rfl

/-- Temporally aggregated total reservoir outflow balance. -/
def IsTsaOutflow (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), s.qOut n r = s.qBr n r + s.qTr n r
lemma isTsaOutflow_def (s : AggregatedScenarioDecision N R) :
    IsTsaOutflow s = (∀ (n : Fin N) (r : Fin R), s.qOut n r = s.qBr n r + s.qTr n r) := by rfl

/-- Temporally aggregated bidirectional turbine discharge ramping limits for `r ∈ R \ \{0\}`. -/
def IsTsaRamping (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), 0 < r.1 →
    s.qTr n r - s.qTr n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ *
        ((C ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩).card : ℝ) ≤
      (d.plants n).rampLimit + (d.plants n).rampLimit * (((C r).card : ℝ) - 1) / 2 ∧
    s.qTr n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ -
        s.qTr n r * ((C r).card : ℝ) ≤
      (d.plants n).rampLimit + (d.plants n).rampLimit *
        (((C ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩).card : ℝ) - 1) / 2
lemma isTsaRamping_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : IsTsaRamping d C s =
      (∀ (n : Fin N) (r : Fin R), 0 < r.1 →
        s.qTr n r - s.qTr n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ *
            ((C ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩).card : ℝ) ≤
          (d.plants n).rampLimit + (d.plants n).rampLimit * (((C r).card : ℝ) - 1) / 2 ∧
        s.qTr n ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ -
            s.qTr n r * ((C r).card : ℝ) ≤
          (d.plants n).rampLimit + (d.plants n).rampLimit *
            (((C ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩).card : ℝ) - 1) / 2) := by
  rfl

/-- Temporally aggregated discharge, hydropower, water level, and barrage limits. -/
def IsTsaOperationalBounds (d : CascadeDispatch N Ω K)
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R),
    (s.b n r * (d.plants n).minDischarge ≤ s.qTr n r ∧
      s.qTr n r ≤ (d.plants n).maxDischarge * s.b n r) ∧
    (s.b n r * (d.plants n).minPower ≤ s.pH n r ∧
      s.pH n r ≤ (d.plants n).maxPower * s.b n r) ∧
    ((d.plants n).minLevel ≤ s.l n r ∧ s.l n r ≤ (d.plants n).maxLevel) ∧
    (d.plants n).minBarrage ≤ s.qBr n r
lemma isTsaOperationalBounds_def (d : CascadeDispatch N Ω K)
    (s : AggregatedScenarioDecision N R) : IsTsaOperationalBounds d s =
      (∀ (n : Fin N) (r : Fin R),
        (s.b n r * (d.plants n).minDischarge ≤ s.qTr n r ∧
          s.qTr n r ≤ (d.plants n).maxDischarge * s.b n r) ∧
        (s.b n r * (d.plants n).minPower ≤ s.pH n r ∧
          s.pH n r ≤ (d.plants n).maxPower * s.b n r) ∧
        ((d.plants n).minLevel ≤ s.l n r ∧ s.l n r ≤ (d.plants n).maxLevel) ∧
        (d.plants n).minBarrage ≤ s.qBr n r) := by rfl

/-- Temporally aggregated net hydraulic head definition. -/
def IsTsaHead (d : CascadeDispatch N Ω K) (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), s.h n r = s.l n r - (d.plants n).tailraceLevel
lemma isTsaHead_def (d : CascadeDispatch N Ω K) (s : AggregatedScenarioDecision N R) :
    IsTsaHead d s =
      (∀ (n : Fin N) (r : Fin R), s.h n r = s.l n r - (d.plants n).tailraceLevel) := by rfl

/-- Temporally aggregated McCormick convex envelope constraints on hydropower generation
(`\label{eq:TSA_cen_sto_McCormick1}`–`\label{eq:TSA_cen_sto_McCormick4}`). -/
def IsTsaMcCormick (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R), let Kr : ℝ := ((C r).card : ℝ)
    d.hydroFactor n * (d.plants n).minHead * s.qTr n r ≤ s.pH n r ∧
    d.hydroFactor n * ((d.plants n).maxDischarge * (s.h n r / Kr +
      (Kr - 1) / Kr * (d.plants n).minHead) + (d.plants n).maxHead * s.qTr n r -
      (d.plants n).maxDischarge * (d.plants n).maxHead) ≤ s.pH n r ∧
    s.pH n r ≤ d.hydroFactor n * (d.plants n).maxHead * s.qTr n r ∧
    s.pH n r ≤ d.hydroFactor n * ((d.plants n).maxDischarge * (s.h n r / Kr +
      (Kr - 1) / Kr * (d.plants n).maxHead) + (d.plants n).minHead * s.qTr n r -
      (d.plants n).maxDischarge * (d.plants n).minHead)
lemma isTsaMcCormick_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : IsTsaMcCormick d C s =
      (∀ (n : Fin N) (r : Fin R), let Kr : ℝ := ((C r).card : ℝ)
        d.hydroFactor n * (d.plants n).minHead * s.qTr n r ≤ s.pH n r ∧
        d.hydroFactor n * ((d.plants n).maxDischarge * (s.h n r / Kr +
          (Kr - 1) / Kr * (d.plants n).minHead) + (d.plants n).maxHead * s.qTr n r -
          (d.plants n).maxDischarge * (d.plants n).maxHead) ≤ s.pH n r ∧
        s.pH n r ≤ d.hydroFactor n * (d.plants n).maxHead * s.qTr n r ∧
        s.pH n r ≤ d.hydroFactor n * ((d.plants n).maxDischarge * (s.h n r / Kr +
          (Kr - 1) / Kr * (d.plants n).maxHead) + (d.plants n).minHead * s.qTr n r -
          (d.plants n).maxDischarge * (d.plants n).minHead)) := by rfl

/-- Temporally aggregated wind, solar, and total hybrid power balance constraints
(`\label{eq:TSA_cen_sto_wind}`–`\label{eq:TSA_cen_sto_power_balance}`). -/
def IsTsaVRESAndBalance (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (s : AggregatedScenarioDecision N R) : Prop :=
  (∀ r : Fin R, 0 ≤ s.pW r ∧
    s.pW r ≤ (d.windCapacity / ((C r).card : ℝ)) * ∑ k ∈ C r, d.windFactor ω k) ∧
  (∀ r : Fin R, 0 ≤ s.pS r ∧
    s.pS r ≤ (d.solarCapacity / ((C r).card : ℝ)) * ∑ k ∈ C r, d.solarFactor ω k) ∧
  (∀ r : Fin R, s.p r = (∑ n : Fin N, s.pH n r) + s.pW r + s.pS r)
lemma isTsaVRESAndBalance_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (s : AggregatedScenarioDecision N R) : IsTsaVRESAndBalance d C ω s =
      ((∀ r : Fin R, 0 ≤ s.pW r ∧
        s.pW r ≤ (d.windCapacity / ((C r).card : ℝ)) * ∑ k ∈ C r, d.windFactor ω k) ∧
      (∀ r : Fin R, 0 ≤ s.pS r ∧
        s.pS r ≤ (d.solarCapacity / ((C r).card : ℝ)) * ∑ k ∈ C r, d.solarFactor ω k) ∧
      (∀ r : Fin R, s.p r = (∑ n : Fin N, s.pH n r) + s.pW r + s.pS r)) := by rfl

/-- Discrete cluster-fraction commitment constraint:
`\bar{b}_{n,\omega,t+r|t} \in \{m / K_r \mid m = 0, \dots, K_r\}`. -/
def IsTsaBinaryAverage (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : Prop :=
  ∀ (n : Fin N) (r : Fin R),
    ∃ m : ℕ, m ≤ (C r).card ∧ s.b n r = (m : ℝ) / ((C r).card : ℝ)
lemma isTsaBinaryAverage_def (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : IsTsaBinaryAverage C s =
      (∀ (n : Fin N) (r : Fin R),
        ∃ m : ℕ, m ≤ (C r).card ∧ s.b n r = (m : ℝ) / ((C r).card : ℝ)) := by rfl

/-- Complete scenario-wise feasibility predicate for a temporally aggregated trajectory `s`
under scenario `\omega`. -/
def IsTsaScenarioFeasible (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (s : AggregatedScenarioDecision N R) : Prop :=
  IsTsaWaterLevelDyn d C s ∧ IsTsaWaterLevelBoundary d s ∧ IsTsaInflow d C ω s ∧
  IsTsaOutflow s ∧ IsTsaRamping d C s ∧ IsTsaOperationalBounds d s ∧ IsTsaHead d s ∧
  IsTsaMcCormick d C s ∧ IsTsaVRESAndBalance d C ω s ∧ IsTsaBinaryAverage C s
lemma isTsaScenarioFeasible_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) (s : AggregatedScenarioDecision N R) : IsTsaScenarioFeasible d C ω s =
      (IsTsaWaterLevelDyn d C s ∧ IsTsaWaterLevelBoundary d s ∧ IsTsaInflow d C ω s ∧
        IsTsaOutflow s ∧ IsTsaRamping d C s ∧ IsTsaOperationalBounds d s ∧
        IsTsaHead d s ∧ IsTsaMcCormick d C s ∧ IsTsaVRESAndBalance d C ω s ∧
        IsTsaBinaryAverage C s) := by rfl
@[simp, grind =] lemma isTsaScenarioFeasible_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {ω : Fin Ω} {s : AggregatedScenarioDecision N R} :
    IsTsaScenarioFeasible d C ω s ↔
      IsTsaWaterLevelDyn d C s ∧ IsTsaWaterLevelBoundary d s ∧ IsTsaInflow d C ω s ∧
        IsTsaOutflow s ∧ IsTsaRamping d C s ∧ IsTsaOperationalBounds d s ∧
        IsTsaHead d s ∧ IsTsaMcCormick d C s ∧ IsTsaVRESAndBalance d C ω s ∧
        IsTsaBinaryAverage C s := by exact Iff.rfl

section TsaScenarioProjections

variable {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)} {ω : Fin Ω}
variable {s : AggregatedScenarioDecision N R}

lemma IsTsaScenarioFeasible.waterLevelDyn (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaWaterLevelDyn d C s := (isTsaScenarioFeasible_iff.mp h).1
lemma IsTsaScenarioFeasible.waterLevelBoundary (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaWaterLevelBoundary d s := (isTsaScenarioFeasible_iff.mp h).2.1
lemma IsTsaScenarioFeasible.inflow (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaInflow d C ω s := (isTsaScenarioFeasible_iff.mp h).2.2.1
lemma IsTsaScenarioFeasible.outflow (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaOutflow s := (isTsaScenarioFeasible_iff.mp h).2.2.2.1
lemma IsTsaScenarioFeasible.ramping (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaRamping d C s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.1
lemma IsTsaScenarioFeasible.operationalBounds (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaOperationalBounds d s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.2.1
lemma IsTsaScenarioFeasible.head (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaHead d s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.2.2.1
lemma IsTsaScenarioFeasible.mcCormick (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaMcCormick d C s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.2.2.2.1
lemma IsTsaScenarioFeasible.vresAndBalance (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaVRESAndBalance d C ω s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.2.2.2.2.1
lemma IsTsaScenarioFeasible.binaryAverage (h : IsTsaScenarioFeasible d C ω s) :
    IsTsaBinaryAverage C s := (isTsaScenarioFeasible_iff.mp h).2.2.2.2.2.2.2.2.2

end TsaScenarioProjections

/-- Non-anticipativity constraints linking first-stage decisions
`\boldsymbol{\bar{u}}^{\mathrm{h}}`, `\boldsymbol{\bar{u}}^{\mathrm{vRES}}` to scenario
decisions at `r = 0`. -/
def IsTsaNonAnticipative (z : AggregatedDecision N Ω R) : Prop :=
  ∀ hr : 0 < R,
    (∀ (n : Fin N) (ω : Fin Ω),
      ((z.scen ω).qBr n ⟨0, hr⟩, (z.scen ω).qTr n ⟨0, hr⟩) = z.uH n) ∧
    (∀ ω : Fin Ω, ((z.scen ω).pW ⟨0, hr⟩, (z.scen ω).pS ⟨0, hr⟩) = z.uVRES)
lemma isTsaNonAnticipative_def (z : AggregatedDecision N Ω R) : IsTsaNonAnticipative z =
      (∀ hr : 0 < R, (∀ (n : Fin N) (ω : Fin Ω),
          ((z.scen ω).qBr n ⟨0, hr⟩, (z.scen ω).qTr n ⟨0, hr⟩) = z.uH n) ∧
        (∀ ω : Fin Ω, ((z.scen ω).pW ⟨0, hr⟩, (z.scen ω).pS ⟨0, hr⟩) = z.uVRES)) := by rfl

/-- Temporally aggregated centralized stochastic MPC feasibility predicate. -/
def IsTsaFeasible (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (z : AggregatedDecision N Ω R) : Prop :=
  (∀ ω : Fin Ω, IsTsaScenarioFeasible d C ω (z.scen ω)) ∧ IsTsaNonAnticipative z
lemma isTsaFeasible_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (z : AggregatedDecision N Ω R) : IsTsaFeasible d C z =
      ((∀ ω : Fin Ω, IsTsaScenarioFeasible d C ω (z.scen ω)) ∧ IsTsaNonAnticipative z) := by rfl
@[simp, grind =] lemma isTsaFeasible_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {z : AggregatedDecision N Ω R} : IsTsaFeasible d C z ↔
      (∀ ω : Fin Ω, IsTsaScenarioFeasible d C ω (z.scen ω)) ∧
        IsTsaNonAnticipative z := by exact Iff.rfl
lemma IsTsaFeasible.scen {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {z : AggregatedDecision N Ω R} (h : IsTsaFeasible d C z) (ω : Fin Ω) :
    IsTsaScenarioFeasible d C ω (z.scen ω) := (isTsaFeasible_iff.mp h).1 ω
lemma IsTsaFeasible.nonAnticipative {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {z : AggregatedDecision N Ω R} (h : IsTsaFeasible d C z) :
    IsTsaNonAnticipative z := (isTsaFeasible_iff.mp h).2

/-- Feasible set of the temporally aggregated centralized stochastic MPC problem. -/
def tsaFeasibleSet (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    Set (AggregatedDecision N Ω R) := {z | IsTsaFeasible d C z}
lemma tsaFeasibleSet_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    tsaFeasibleSet d C = {z | IsTsaFeasible d C z} := by rfl
@[simp, grind =] lemma mem_tsaFeasibleSet_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {z : AggregatedDecision N Ω R} :
    z ∈ tsaFeasibleSet d C ↔ IsTsaFeasible d C z := by exact Iff.rfl

end TsaConstraints

/-! ### 3. Temporally aggregated objective and optimal value -/

section TsaObjective

variable {N Ω K R : ℕ}

/-- Scenario-level cluster-weighted squared tracking objective
`\sum_{r \in R} K_r (\bar{p}_{\omega,t+r|t} - \bar{P}^{ref}_{t+r})^2`. -/
noncomputable def tsaScenarioObj (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : ℝ :=
  ∑ r : Fin R, ((C r).card : ℝ) * (s.p r - clusterRefMean d C r) ^ 2
lemma tsaScenarioObj_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : tsaScenarioObj d C s =
      ∑ r : Fin R, ((C r).card : ℝ) * (s.p r - clusterRefMean d C r) ^ 2 := by rfl
@[simp, grind =] lemma tsaScenarioObj_apply (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (s : AggregatedScenarioDecision N R) : tsaScenarioObj d C s =
      ∑ r : Fin R, ((C r).card : ℝ) * (s.p r - clusterRefMean d C r) ^ 2 := by rfl

/-- Expected temporally aggregated objective. -/
noncomputable def tsaObj (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (z : AggregatedDecision N Ω R) : ℝ :=
  ∑ ω : Fin Ω, d.pi ω * tsaScenarioObj d C (z.scen ω)
lemma tsaObj_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (z : AggregatedDecision N Ω R) :
    tsaObj d C z = ∑ ω : Fin Ω, d.pi ω * tsaScenarioObj d C (z.scen ω) := by rfl
@[simp, grind =] lemma tsaObj_apply (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (z : AggregatedDecision N Ω R) :
    tsaObj d C z = ∑ ω : Fin Ω, d.pi ω * tsaScenarioObj d C (z.scen ω) := by rfl

/-- Optimal objective value `\bar{F}^{\star}` of the temporally aggregated centralized
stochastic MPC problem. -/
noncomputable def tsaOptVal (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) : ℝ :=
  sInf (tsaObj d C '' tsaFeasibleSet d C)
lemma tsaOptVal_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) :
    tsaOptVal d C = sInf (tsaObj d C '' tsaFeasibleSet d C) := by rfl

/-- Nonnegativity of `tsaScenarioObj`. -/
theorem tsaScenarioObj_nonneg (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (s : AggregatedScenarioDecision N R) : 0 ≤ tsaScenarioObj d C s := by
  rw [tsaScenarioObj_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `tsaObj` when scenario probabilities are nonnegative. -/
theorem tsaObj_nonneg {d : CascadeDispatch N Ω K} (C : Fin R → Finset (Fin K))
    (hpi : ∀ ω, 0 ≤ d.pi ω) (z : AggregatedDecision N Ω R) : 0 ≤ tsaObj d C z := by
  rw [tsaObj_apply]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hpi ω) (tsaScenarioObj_nonneg d C (z.scen ω))

/-- Lower-boundedness of any image of `tsaObj` when scenario probabilities are nonnegative. -/
theorem bddBelow_tsaObj_image {d : CascadeDispatch N Ω K} (C : Fin R → Finset (Fin K))
    (hpi : ∀ ω, 0 ≤ d.pi ω) (S : Set (AggregatedDecision N Ω R)) :
    BddBelow (tsaObj d C '' S) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact tsaObj_nonneg C hpi z⟩

/-- Every feasible temporally aggregated solution bounds `tsaOptVal d C` from above when
probabilities are nonnegative. -/
theorem tsaOptVal_le_of_feasible {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hpi : ∀ ω, 0 ≤ d.pi ω) {z : AggregatedDecision N Ω R} (hz : IsTsaFeasible d C z) :
    tsaOptVal d C ≤ tsaObj d C z := by
  rw [tsaOptVal_def]
  exact csInf_le (bddBelow_tsaObj_image C hpi _) ⟨z, hz, rfl⟩

end TsaObjective

/-! ### 4. Aggregation maps (`clusterMaxIdx` repair and verbatim `clusterMinIdx`) -/

section AggregationMaps

variable {N Ω K R : ℕ}

/-- Repaired scenario-level aggregation mapping
(`\label{prop_agg_vars1}`–`\label{prop_agg_vars11}` with `Optimization.clusterMaxIdx` for `h`
and `l`). -/
noncomputable def aggregateScenarioDecision (C : Fin R → Finset (Fin K))
    (hC : ∀ r, (C r).Nonempty) (s : FullScaleScenarioDecision N K) :
    AggregatedScenarioDecision N R where
  p r := (∑ k ∈ C r, s.p k) / ((C r).card : ℝ)
  pH n r := (∑ k ∈ C r, s.pH n k) / ((C r).card : ℝ)
  pW r := (∑ k ∈ C r, s.pW k) / ((C r).card : ℝ)
  pS r := (∑ k ∈ C r, s.pS k) / ((C r).card : ℝ)
  l n r := s.l n (clusterMaxIdx C hC r)
  qIn n r := (∑ k ∈ C r, s.qIn n k) / ((C r).card : ℝ)
  qOut n r := (∑ k ∈ C r, s.qOut n k) / ((C r).card : ℝ)
  qTr n r := (∑ k ∈ C r, s.qTr n k) / ((C r).card : ℝ)
  qBr n r := (∑ k ∈ C r, s.qBr n k) / ((C r).card : ℝ)
  h n r := s.h n (clusterMaxIdx C hC r)
  b n r := (∑ k ∈ C r, s.b n k) / ((C r).card : ℝ)

/-- Repaired aggregation mapping taking a full-scale decision `z` to an aggregated decision via
`aggregateScenarioDecision` and preserved first-stage actions. -/
noncomputable def aggregateDecision (C : Fin R → Finset (Fin K)) (hC : ∀ r, (C r).Nonempty)
    (z : FullScaleDecision N Ω K) : AggregatedDecision N Ω R where
  uH := z.uH
  uVRES := z.uVRES
  scen ω := aggregateScenarioDecision C hC (z.scen ω)

/-- Verbatim paper scenario aggregation mapping
(`\label{prop_agg_vars1}`–`\label{prop_agg_vars11}` using `Optimization.clusterMinIdx` for `h`
and `l`). -/
noncomputable def aggregateScenarioDecisionMin (C : Fin R → Finset (Fin K))
    (hC : ∀ r, (C r).Nonempty) (s : FullScaleScenarioDecision N K) :
    AggregatedScenarioDecision N R where
  p r := (∑ k ∈ C r, s.p k) / ((C r).card : ℝ)
  pH n r := (∑ k ∈ C r, s.pH n k) / ((C r).card : ℝ)
  pW r := (∑ k ∈ C r, s.pW k) / ((C r).card : ℝ)
  pS r := (∑ k ∈ C r, s.pS k) / ((C r).card : ℝ)
  l n r := s.l n (clusterMinIdx C hC r)
  qIn n r := (∑ k ∈ C r, s.qIn n k) / ((C r).card : ℝ)
  qOut n r := (∑ k ∈ C r, s.qOut n k) / ((C r).card : ℝ)
  qTr n r := (∑ k ∈ C r, s.qTr n k) / ((C r).card : ℝ)
  qBr n r := (∑ k ∈ C r, s.qBr n k) / ((C r).card : ℝ)
  h n r := s.h n (clusterMinIdx C hC r)
  b n r := (∑ k ∈ C r, s.b n k) / ((C r).card : ℝ)

/-- Verbatim paper aggregation mapping taking a full-scale decision `z` to an aggregated decision
using `aggregateScenarioDecisionMin`. -/
noncomputable def aggregateDecisionMin (C : Fin R → Finset (Fin K)) (hC : ∀ r, (C r).Nonempty)
    (z : FullScaleDecision N Ω K) : AggregatedDecision N Ω R where
  uH := z.uH
  uVRES := z.uVRES
  scen ω := aggregateScenarioDecisionMin C hC (z.scen ω)

section AggFieldLemmas

variable (C : Fin R → Finset (Fin K)) (hC : ∀ r, (C r).Nonempty)
  (s : FullScaleScenarioDecision N K) (z : FullScaleDecision N Ω K)

@[simp, grind =] lemma aggregateScenarioDecision_p (r : Fin R) :
    (aggregateScenarioDecision C hC s).p r = (∑ k ∈ C r, s.p k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_pH (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).pH n r = (∑ k ∈ C r, s.pH n k) / ((C r).card : ℝ) := by
  rfl
@[simp, grind =] lemma aggregateScenarioDecision_pW (r : Fin R) :
    (aggregateScenarioDecision C hC s).pW r = (∑ k ∈ C r, s.pW k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_pS (r : Fin R) :
    (aggregateScenarioDecision C hC s).pS r = (∑ k ∈ C r, s.pS k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_l (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).l n r = s.l n (clusterMaxIdx C hC r) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_qIn (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).qIn n r =
      (∑ k ∈ C r, s.qIn n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_qOut (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).qOut n r =
      (∑ k ∈ C r, s.qOut n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_qTr (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).qTr n r =
      (∑ k ∈ C r, s.qTr n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_qBr (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).qBr n r =
      (∑ k ∈ C r, s.qBr n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_h (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).h n r = s.h n (clusterMaxIdx C hC r) := by rfl
@[simp, grind =] lemma aggregateScenarioDecision_b (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecision C hC s).b n r = (∑ k ∈ C r, s.b n k) / ((C r).card : ℝ) := by
  rfl
@[simp, grind =] lemma aggregateDecision_uH : (aggregateDecision C hC z).uH = z.uH := by rfl
@[simp, grind =] lemma aggregateDecision_uVRES :
    (aggregateDecision C hC z).uVRES = z.uVRES := by rfl
@[simp, grind =] lemma aggregateDecision_scen (ω : Fin Ω) :
    (aggregateDecision C hC z).scen ω = aggregateScenarioDecision C hC (z.scen ω) := by rfl

@[simp, grind =] lemma aggregateScenarioDecisionMin_p (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).p r = (∑ k ∈ C r, s.p k) / ((C r).card : ℝ) := by
  rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_pH (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).pH n r =
      (∑ k ∈ C r, s.pH n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_pW (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).pW r =
      (∑ k ∈ C r, s.pW k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_pS (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).pS r =
      (∑ k ∈ C r, s.pS k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_l (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).l n r = s.l n (clusterMinIdx C hC r) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_qIn (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).qIn n r =
      (∑ k ∈ C r, s.qIn n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_qOut (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).qOut n r =
      (∑ k ∈ C r, s.qOut n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_qTr (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).qTr n r =
      (∑ k ∈ C r, s.qTr n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_qBr (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).qBr n r =
      (∑ k ∈ C r, s.qBr n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_h (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).h n r = s.h n (clusterMinIdx C hC r) := by rfl
@[simp, grind =] lemma aggregateScenarioDecisionMin_b (n : Fin N) (r : Fin R) :
    (aggregateScenarioDecisionMin C hC s).b n r =
      (∑ k ∈ C r, s.b n k) / ((C r).card : ℝ) := by rfl
@[simp, grind =] lemma aggregateDecisionMin_uH :
    (aggregateDecisionMin C hC z).uH = z.uH := by rfl
@[simp, grind =] lemma aggregateDecisionMin_uVRES :
    (aggregateDecisionMin C hC z).uVRES = z.uVRES := by rfl
@[simp, grind =] lemma aggregateDecisionMin_scen (ω : Fin Ω) :
    (aggregateDecisionMin C hC z).scen ω =
      aggregateScenarioDecisionMin C hC (z.scen ω) := by rfl

end AggFieldLemmas

end AggregationMaps

/-! ### 5. Proposition 1: Feasibility and Objective Lower Bound -/

section MainResult

variable {N Ω K R : ℕ}

private lemma cluster_card_pos {C : Fin R → Finset (Fin K)}
    (hC : ∀ r, (C r).Nonempty) (r : Fin R) : (0 : ℝ) < ((C r).card : ℝ) :=
  Nat.cast_pos.mpr (hC r).card_pos

private lemma cluster_card_ne_zero {C : Fin R → Finset (Fin K)}
    (hC : ∀ r, (C r).Nonempty) (r : Fin R) : ((C r).card : ℝ) ≠ 0 :=
  (cluster_card_pos hC r).ne'

private lemma div_card_mul_le_div_card {A : Finset (Fin K)} {f g : Fin K → ℝ} {c : ℝ}
    (h : ∀ k ∈ A, f k * c ≤ g k) :
    ((∑ k ∈ A, f k) / (A.card : ℝ)) * c ≤ (∑ k ∈ A, g k) / (A.card : ℝ) := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul]; exact Finset.sum_le_sum h

private lemma div_card_le_mul_div_card {A : Finset (Fin K)} {f g : Fin K → ℝ} {c : ℝ}
    (h : ∀ k ∈ A, f k ≤ c * g k) :
    (∑ k ∈ A, f k) / (A.card : ℝ) ≤ c * ((∑ k ∈ A, g k) / (A.card : ℝ)) := by
  rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum h

private lemma mul_div_card_le_div_card {A : Finset (Fin K)} {f g : Fin K → ℝ} {c : ℝ}
    (h : ∀ k ∈ A, c * f k ≤ g k) :
    c * ((∑ k ∈ A, f k) / (A.card : ℝ)) ≤ (∑ k ∈ A, g k) / (A.card : ℝ) := by
  rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum h

/-- Any chronological partition of a positive horizon `0 < K` has a positive number of clusters
`0 < R`. -/
theorem pos_clusters_of_chronologicalPartition {C : Fin R → Finset (Fin K)} (hK : 0 < K)
    (hPart : IsChronologicalPartition C) : 0 < R := by
  by_contra hNot
  have hR0 : R = 0 := Nat.eq_zero_of_not_pos hNot
  subst hR0
  obtain ⟨r, _⟩ := hPart.exists_mem ⟨0, hK⟩
  exact Fin.elim0 r

/-- Preservation of inflow balance under `aggregateScenarioDecision`. -/
theorem isTsaInflow_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hC : ∀ r, (C r).Nonempty) {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (hIn : IsFullScaleInflow d ω s) :
    IsTsaInflow d C ω (aggregateScenarioDecision C hC s) := by
  rw [isTsaInflow_def]; rw [isFullScaleInflow_def] at hIn
  intro n r; refine ⟨fun hn ↦ ?_, fun hn0 ↦ ?_⟩
  · let nPrev : Fin N := ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩
    simp only [aggregateScenarioDecision_qIn, aggregateScenarioDecision_qBr,
      aggregateScenarioDecision_qTr, clusterExtInflowMean_apply]
    have hSum : ∑ k ∈ C r, s.qIn n k =
        ∑ k ∈ C r, (s.qBr nPrev k + s.qTr nPrev k + d.extInflow n ω k) :=
      Finset.sum_congr rfl fun k _ ↦ (hIn n k).1 hn
    rw [hSum, Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
  · simp only [aggregateScenarioDecision_qIn, clusterExtInflowMean_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ (hIn n k).2 hn0]

/-- Preservation of outflow balance under
`aggregateScenarioDecision`. -/
theorem isTsaOutflow_aggregateScenarioDecision {C : Fin R → Finset (Fin K)}
    (hC : ∀ r, (C r).Nonempty) {s : FullScaleScenarioDecision N K}
    (hOut : IsFullScaleOutflow s) : IsTsaOutflow (aggregateScenarioDecision C hC s) := by
  rw [isTsaOutflow_def]; rw [isFullScaleOutflow_def] at hOut
  intro n r
  simp only [aggregateScenarioDecision_qOut, aggregateScenarioDecision_qBr,
    aggregateScenarioDecision_qTr]
  rw [Finset.sum_congr rfl fun k _ ↦ hOut n k, Finset.sum_add_distrib, add_div]

/-- Preservation of operational discharge, hydropower, forebay level, and barrage bounds
(`\label{prop:TSA_cen_sto_tr_lim}`–`\label{prop:TSA_cen_sto_br_lim}`) under
`aggregateScenarioDecision`. -/
theorem isTsaOperationalBounds_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hC : ∀ r, (C r).Nonempty)
    {s : FullScaleScenarioDecision N K} (hOp : IsFullScaleOperationalBounds d s) :
    IsTsaOperationalBounds d (aggregateScenarioDecision C hC s) := by
  rw [isTsaOperationalBounds_def]; rw [isFullScaleOperationalBounds_def] at hOp
  intro n r
  have hKrPos : (0 : ℝ) < ((C r).card : ℝ) := cluster_card_pos hC r
  simp only [aggregateScenarioDecision_b, aggregateScenarioDecision_qTr,
    aggregateScenarioDecision_pH, aggregateScenarioDecision_l, aggregateScenarioDecision_qBr]
  refine ⟨⟨div_card_mul_le_div_card fun k _ ↦ (hOp n k).1.1,
      div_card_le_mul_div_card fun k _ ↦ (hOp n k).1.2⟩,
    ⟨div_card_mul_le_div_card fun k _ ↦ (hOp n k).2.1.1,
      div_card_le_mul_div_card fun k _ ↦ (hOp n k).2.1.2⟩,
    (hOp n (clusterMaxIdx C hC r)).2.2.2.1, ?_⟩
  have hSum : ((C r).card : ℝ) * (d.plants n).minBarrage ≤ ∑ k ∈ C r, s.qBr n k := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun k _ ↦ (hOp n k).2.2.2.2
  exact (le_div_iff₀ hKrPos).mpr (by linarith)

/-- Preservation of net hydraulic head under
`aggregateScenarioDecision`. -/
theorem isTsaHead_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hC : ∀ r, (C r).Nonempty)
    {s : FullScaleScenarioDecision N K} (hHd : IsFullScaleHead d s) :
    IsTsaHead d (aggregateScenarioDecision C hC s) := by
  rw [isTsaHead_def]; rw [isFullScaleHead_def] at hHd
  intro n r
  simp only [aggregateScenarioDecision_h, aggregateScenarioDecision_l]
  exact hHd n (clusterMaxIdx C hC r)

/-- Preservation of wind, solar, and total power balance (`\label{prop:TSA_cen_sto_wind}`–
`\label{prop:TSA_cen_sto_power_balance}`) under `aggregateScenarioDecision`. -/
theorem isTsaVRESAndBalance_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hC : ∀ r, (C r).Nonempty) {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (hVB : IsFullScaleVRESAndBalance d ω s) :
    IsTsaVRESAndBalance d C ω (aggregateScenarioDecision C hC s) := by
  rw [isTsaVRESAndBalance_def]; rw [isFullScaleVRESAndBalance_def] at hVB
  obtain ⟨hW, hS, hBal⟩ := hVB
  simp only [aggregateScenarioDecision_pW, aggregateScenarioDecision_pS,
    aggregateScenarioDecision_p, aggregateScenarioDecision_pH]
  refine ⟨fun r ↦ ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ (hW k).1) (cluster_card_pos hC r).le,
    ?_⟩, fun r ↦ ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ (hS k).1) (cluster_card_pos hC r).le,
    ?_⟩, fun r ↦ ?_⟩
  · have hSum : ∑ k ∈ C r, s.pW k ≤ (∑ k ∈ C r, d.windFactor ω k) * d.windCapacity := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ (hW k).2
    exact (div_le_div_of_nonneg_right hSum (cluster_card_pos hC r).le).trans_eq (by ring)
  · have hSum : ∑ k ∈ C r, s.pS k ≤ (∑ k ∈ C r, d.solarFactor ω k) * d.solarCapacity := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ (hS k).2
    exact (div_le_div_of_nonneg_right hSum (cluster_card_pos hC r).le).trans_eq (by ring)
  · have hSum : ∑ k ∈ C r, s.p k =
        (∑ n : Fin N, ∑ k ∈ C r, s.pH n k) + ∑ k ∈ C r, s.pW k + ∑ k ∈ C r, s.pS k := by
      rw [Finset.sum_congr rfl fun k _ ↦ hBal k, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_comm]
    rw [hSum, add_div, add_div]; congr 2; simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma point_add_card_sub_one_mul_le_sum {A : Finset (Fin K)} {k₀ : Fin K}
    (hk₀ : k₀ ∈ A) {u : Fin K → ℝ} {m : ℝ} (hm : ∀ k ∈ A, m ≤ u k) :
    u k₀ + ((A.card : ℝ) - 1) * m ≤ ∑ k ∈ A, u k := by
  rw [← Finset.add_sum_erase A u hk₀]
  have hCard : ((A.erase k₀).card : ℝ) = (A.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hk₀, Nat.cast_sub (Finset.card_pos.mpr ⟨k₀, hk₀⟩), Nat.cast_one]
  have hErase : ((A.card : ℝ) - 1) * m ≤ ∑ k ∈ A.erase k₀, u k := by
    rw [← hCard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ hm k (Finset.mem_of_mem_erase hk)
  linarith

private lemma sum_le_point_add_card_sub_one_mul {A : Finset (Fin K)} {k₀ : Fin K}
    (hk₀ : k₀ ∈ A) {u : Fin K → ℝ} {M : ℝ} (hM : ∀ k ∈ A, u k ≤ M) :
    ∑ k ∈ A, u k ≤ u k₀ + ((A.card : ℝ) - 1) * M := by
  rw [← Finset.add_sum_erase A u hk₀]
  have hCard : ((A.erase k₀).card : ℝ) = (A.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hk₀, Nat.cast_sub (Finset.card_pos.mpr ⟨k₀, hk₀⟩), Nat.cast_one]
  have hErase : ∑ k ∈ A.erase k₀, u k ≤ ((A.card : ℝ) - 1) * M := by
    rw [← hCard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ hM k (Finset.mem_of_mem_erase hk)
  linarith

private lemma sum_mcCormick_linear_eq (A : Finset (Fin K)) (c Q H : ℝ) (h q : Fin K → ℝ) :
    ∑ k ∈ A, c * (Q * h k + H * q k - Q * H) =
      c * (Q * ∑ k ∈ A, h k + H * ∑ k ∈ A, q k - (A.card : ℝ) * Q * H) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring

private lemma div_card_mcCormick_eq (c Q H hVal qSum Kval Hbound : ℝ) (hK : Kval ≠ 0) :
    c * (Q * (hVal / Kval + (Kval - 1) / Kval * Hbound) + H * (qSum / Kval) - Q * H) =
      (c * (Q * (hVal + (Kval - 1) * Hbound) + H * qSum - Kval * Q * H)) / Kval := by
  field_simp

private lemma mul_add_sub_mono {c Q A B X Y : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hAB : A ≤ B) :
    c * (Q * A + X - Y) ≤ c * (Q * B + X - Y) := by
  have := mul_le_mul_of_nonneg_left hAB hQ
  exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- Preservation of the McCormick convex envelope (`\label{prop:TSA_cen_sto_McCormick1}`–
`\label{prop:TSA_cen_sto_McCormick4}`) under `aggregateScenarioDecision`. -/
theorem isTsaMcCormick_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hc : ∀ n, 0 ≤ d.hydroFactor n)
    (hqmax : ∀ n, 0 ≤ (d.plants n).maxDischarge) (hC : ∀ r, (C r).Nonempty)
    {s : FullScaleScenarioDecision N K} (hMc : IsFullScaleMcCormick d s)
    (hh : ∀ n k, (d.plants n).minHead ≤ s.h n k ∧ s.h n k ≤ (d.plants n).maxHead) :
    IsTsaMcCormick d C (aggregateScenarioDecision C hC s) := by
  rw [isTsaMcCormick_def]; rw [isFullScaleMcCormick_def] at hMc
  intro n r; dsimp only
  simp only [aggregateScenarioDecision_pH, aggregateScenarioDecision_qTr,
    aggregateScenarioDecision_h]
  set Kr : ℝ := ((C r).card : ℝ); have hKrPos : 0 < Kr := cluster_card_pos hC r
  set kMax : Fin K := clusterMaxIdx C hC r; have hkMax : kMax ∈ C r := clusterMaxIdx_mem C hC r
  refine ⟨mul_div_card_le_div_card fun k _ ↦ (hMc n k).1, ?_,
    div_card_le_mul_div_card fun k _ ↦ (hMc n k).2.2.1, ?_⟩
  · have hSum := Finset.sum_le_sum fun k (_ : k ∈ C r) ↦ (hMc n k).2.1
    rw [sum_mcCormick_linear_eq] at hSum
    have hOuter := mul_add_sub_mono (hc n) (hqmax n)
      (point_add_card_sub_one_mul_le_sum hkMax fun k _ ↦ (hh n k).1)
      (X := (d.plants n).maxHead * ∑ k ∈ C r, s.qTr n k)
      (Y := Kr * (d.plants n).maxDischarge * (d.plants n).maxHead)
    rw [div_card_mcCormick_eq _ _ _ _ _ _ _ hKrPos.ne']
    exact div_le_div_of_nonneg_right (hOuter.trans hSum) hKrPos.le
  · have hSum := Finset.sum_le_sum fun k (_ : k ∈ C r) ↦ (hMc n k).2.2.2
    rw [sum_mcCormick_linear_eq] at hSum
    have hOuter := mul_add_sub_mono (hc n) (hqmax n)
      (sum_le_point_add_card_sub_one_mul hkMax fun k _ ↦ (hh n k).2)
      (X := (d.plants n).minHead * ∑ k ∈ C r, s.qTr n k)
      (Y := Kr * (d.plants n).maxDischarge * (d.plants n).minHead)
    rw [div_card_mcCormick_eq _ _ _ _ _ _ _ hKrPos.ne']
    exact div_le_div_of_nonneg_right (hSum.trans hOuter) hKrPos.le

/-- Preservation of water-level dynamics via
contiguous block telescoping (`sum_cluster_diff_eq_clusterMaxIdx_sub`). -/
theorem isTsaWaterLevelDyn_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hPart : IsChronologicalPartition C)
    {s : FullScaleScenarioDecision N K} (hDyn : IsFullScaleWaterLevelDyn d s) :
    IsTsaWaterLevelDyn d C (aggregateScenarioDecision C hPart.nonempty s) := by
  rw [isTsaWaterLevelDyn_def]; rw [isFullScaleWaterLevelDyn_def] at hDyn
  intro n r hr
  simp only [aggregateScenarioDecision_l, aggregateScenarioDecision_qIn,
    aggregateScenarioDecision_qOut]
  have hTele := sum_cluster_diff_eq_clusterMaxIdx_sub hPart (s.l n) hr
  have hStepSum : ∑ k ∈ C r, (s.l n k - s.l n ⟨k.1 - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) =
      ((∑ k ∈ C r, s.qIn n k) - ∑ k ∈ C r, s.qOut n k) * d.delta / (d.plants n).surfaceArea := by
    have hCongr : ∑ k ∈ C r, (s.l n k - s.l n ⟨k.1 - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) =
        ∑ k ∈ C r, (s.qIn n k - s.qOut n k) * d.delta / (d.plants n).surfaceArea :=
      Finset.sum_congr rfl fun k hk ↦ by
        linarith [hDyn n k (cluster_pos_of_pos hPart hr hk)]
    rw [hCongr]; simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have hKrNe : ((C r).card : ℝ) ≠ 0 := cluster_card_ne_zero hPart.nonempty r
  have hNum : ((C r).card : ℝ) * d.delta *
        ((∑ k ∈ C r, s.qIn n k) / ((C r).card : ℝ) -
          (∑ k ∈ C r, s.qOut n k) / ((C r).card : ℝ)) =
      ((∑ k ∈ C r, s.qIn n k) - ∑ k ∈ C r, s.qOut n k) * d.delta := by field_simp
  rw [hNum]
  linarith [hTele, hStepSum]

/-- Preservation of initial and terminal water-level boundary conditions
under `HasSingletonEndpoints`. -/
theorem isTsaWaterLevelBoundary_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hK : 0 < K) (hPart : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) {s : FullScaleScenarioDecision N K}
    (hBdry : IsFullScaleWaterLevelBoundary d s) :
    IsTsaWaterLevelBoundary d (aggregateScenarioDecision C hPart.nonempty s) := by
  rw [isTsaWaterLevelBoundary_def]; rw [isFullScaleWaterLevelBoundary_def] at hBdry
  intro hr n; simp only [aggregateScenarioDecision_l]
  refine ⟨?_, ?_⟩
  · rw [← clusterMinIdx_eq_clusterMaxIdx_of_card_one hPart.nonempty
        (hEnd.card_eq_one_zero (rfl : (⟨0, hr⟩ : Fin R).1 = 0)),
      clusterMinIdx_zero_eq_zero hPart (rfl : (⟨0, hr⟩ : Fin R).1 = 0) hK]
    exact (hBdry hK n).1
  · rw [clusterMaxIdx_last_eq_last hPart (Nat.sub_add_cancel hr :
      (⟨R - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin R).1 + 1 = R) hK]
    exact (hBdry hK n).2

/-- Preservation of bidirectional turbine discharge ramping via `cluster_avg_sub_prev_sum_le` and
`prev_cluster_avg_sub_sum_le`. -/
theorem isTsaRamping_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hPart : IsChronologicalPartition C)
    {s : FullScaleScenarioDecision N K} (hqNonneg : ∀ n k, 0 ≤ s.qTr n k)
    (hRamp : IsFullScaleRamping d s) :
    IsTsaRamping d C (aggregateScenarioDecision C hPart.nonempty s) := by
  rw [isTsaRamping_def]; rw [isFullScaleRamping_def] at hRamp
  intro n r hr
  let rPrev : Fin R := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩
  simp only [aggregateScenarioDecision_qTr]
  refine ⟨?_, ?_⟩
  · rw [div_mul_cancel₀ _ (cluster_card_ne_zero hPart.nonempty rPrev)]
    exact cluster_avg_sub_prev_sum_le hPart (hqNonneg n) (fun k hk ↦ (hRamp n k hk).1) hr
  · rw [div_mul_cancel₀ _ (cluster_card_ne_zero hPart.nonempty r)]
    exact prev_cluster_avg_sub_sum_le hPart (hqNonneg n) (fun k hk ↦ (hRamp n k hk).2) hr

private lemma exists_nat_sum_eq_of_zero_one {f : Fin K → ℝ}
    (A : Finset (Fin K)) (hf : ∀ k ∈ A, f k = 0 ∨ f k = 1) :
    ∃ m : ℕ, m ≤ A.card ∧ ∑ k ∈ A, f k = (m : ℝ) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hmLe, hmEq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hmEq]
    rcases hf a (Finset.mem_insert_self a s) with h0 | h1
    · exact ⟨m, Nat.le_succ_of_le hmLe, by rw [h0, zero_add]⟩
    · exact ⟨m + 1, Nat.succ_le_succ hmLe, by rw [h1]; push_cast; ring⟩

/-- Preservation of the discrete cluster-fraction commitment constraint under
`aggregateScenarioDecision`. -/
theorem isTsaBinaryAverage_aggregateScenarioDecision {C : Fin R → Finset (Fin K)}
    (hC : ∀ r, (C r).Nonempty) {s : FullScaleScenarioDecision N K}
    (hBin : ∀ n k, s.b n k = 0 ∨ s.b n k = 1) :
    IsTsaBinaryAverage C (aggregateScenarioDecision C hC s) := by
  rw [isTsaBinaryAverage_def]
  intro n r
  obtain ⟨m, hmLe, hmEq⟩ := exists_nat_sum_eq_of_zero_one (C r) fun k _ ↦ hBin n k
  exact ⟨m, hmLe, by simp only [aggregateScenarioDecision_b, hmEq]⟩

/-- Complete scenario-wise feasibility preservation for `aggregateScenarioDecision`. -/
theorem isTsaScenarioFeasible_aggregateScenarioDecision {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {ω : Fin Ω} {s : FullScaleScenarioDecision N K}
    (hd : IsPhysicalDispatch d) (hPart : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) (hs : IsFullScaleScenarioFeasible d ω s) :
    IsTsaScenarioFeasible d C ω (aggregateScenarioDecision C hPart.nonempty s) := by
  have hOp := hs.operationalBounds
  rw [isFullScaleOperationalBounds_def] at hOp
  rw [isTsaScenarioFeasible_iff]
  exact ⟨isTsaWaterLevelDyn_aggregateScenarioDecision hPart hs.waterLevelDyn,
    isTsaWaterLevelBoundary_aggregateScenarioDecision hd.pos_horizon hPart hEnd
      hs.waterLevelBoundary,
    isTsaInflow_aggregateScenarioDecision hPart.nonempty hs.inflow,
    isTsaOutflow_aggregateScenarioDecision hPart.nonempty hs.outflow,
    isTsaRamping_aggregateScenarioDecision hPart (hs.qTr_nonneg hd.minDischarge_nonneg)
      hs.ramping,
    isTsaOperationalBounds_aggregateScenarioDecision hPart.nonempty hs.operationalBounds,
    isTsaHead_aggregateScenarioDecision hPart.nonempty hs.head,
    isTsaMcCormick_aggregateScenarioDecision hd.hydroFactor_nonneg hd.maxDischarge_nonneg
      hPart.nonempty hs.mcCormick hs.head_bounds,
    isTsaVRESAndBalance_aggregateScenarioDecision hPart.nonempty hs.vresAndBalance,
    isTsaBinaryAverage_aggregateScenarioDecision hPart.nonempty
      fun n k ↦ (hOp n k).2.2.1⟩

/-- Preservation of non-anticipativity under `HasSingletonEndpoints`. -/
theorem isTsaNonAnticipative_aggregateDecision {C : Fin R → Finset (Fin K)} (hK : 0 < K)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    {z : FullScaleDecision N Ω K} (hNA : IsFullScaleNonAnticipative z) :
    IsTsaNonAnticipative (aggregateDecision C hPart.nonempty z) := by
  rw [isTsaNonAnticipative_def]; rw [isFullScaleNonAnticipative_def] at hNA
  intro hr
  have hSing : C ⟨0, hr⟩ = {⟨0, hK⟩} :=
    eq_singleton_zero_of_singletonEndpoints hPart hEnd rfl hK
  simp only [aggregateDecision_scen, aggregateDecision_uH, aggregateDecision_uVRES,
    aggregateScenarioDecision_qBr, aggregateScenarioDecision_qTr,
    aggregateScenarioDecision_pW, aggregateScenarioDecision_pS, hSing,
    Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  exact hNA hK

/-- Scenario-wise objective relaxation inequality. -/
theorem tsaScenarioObj_aggregateScenarioDecision_le {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hPart : IsChronologicalPartition C)
    (s : FullScaleScenarioDecision N K) :
    tsaScenarioObj d C (aggregateScenarioDecision C hPart.nonempty s) ≤
      fullScaleScenarioObj d s := by
  rw [tsaScenarioObj_apply, fullScaleScenarioObj_apply]
  simp only [aggregateScenarioDecision_p, clusterRefMean_apply]
  exact sum_cluster_card_mul_sq_mean_sub_le hPart s.p d.powerRef

/-- Expected objective relaxation inequality `\bar{F}(\bar{z}) ≤ F(z)`. -/
theorem tsaObj_aggregateDecision_le {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hPart : IsChronologicalPartition C) (z : FullScaleDecision N Ω K) :
    tsaObj d C (aggregateDecision C hPart.nonempty z) ≤ fullScaleObj d z := by
  rw [tsaObj_apply, fullScaleObj_apply]
  simp only [aggregateDecision_scen]
  exact Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (tsaScenarioObj_aggregateScenarioDecision_le hPart (z.scen ω))
      (hpi ω)

/-- **Proposition 1**: under chronological clustering (`A1`) and
singleton initial/terminal boundary clusters (`A2`), any feasible full-scale solution `z` maps via
`aggregateDecision` to a feasible solution of the temporally aggregated stochastic MPC model
with no larger expected tracking objective value. -/
theorem proposition_main_result {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {z : FullScaleDecision N Ω K} (hd : IsPhysicalDispatch d)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    (hz : IsFullScaleFeasible d z) :
    IsTsaFeasible d C (aggregateDecision C hPart.nonempty z) ∧
      tsaObj d C (aggregateDecision C hPart.nonempty z) ≤ fullScaleObj d z := by
  rw [isFullScaleFeasible_iff] at hz
  refine ⟨?_, tsaObj_aggregateDecision_le hd.pi_nonneg hPart z⟩
  rw [isTsaFeasible_iff]
  exact ⟨fun ω ↦ isTsaScenarioFeasible_aggregateScenarioDecision hd hPart hEnd (hz.1 ω),
    isTsaNonAnticipative_aggregateDecision hd.pos_horizon hPart hEnd hz.2⟩

/-- **Optimal-value lower bound**: when the full-scale problem is feasible, the temporally
aggregated problem yields a valid lower bound `tsaOptVal d C ≤ fullScaleOptVal d`. -/
theorem tsaOptVal_le_fullScaleOptVal {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hd : IsPhysicalDispatch d)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    (hNe : (fullScaleFeasibleSet d).Nonempty) :
    tsaOptVal d C ≤ fullScaleOptVal d := by
  rw [fullScaleOptVal_def]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_fullScaleFeasibleSet_iff] at hz
  obtain ⟨hTsa, hObj⟩ := proposition_main_result hd hPart hEnd hz
  exact (tsaOptVal_le_of_feasible hd.pi_nonneg hTsa).trans hObj

end MainResult

end Papers.arxiv_2510_11998
