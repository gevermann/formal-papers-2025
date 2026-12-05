module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "An Iterative Problem-Driven Scenario Reduction Framework for
   Stochastic Optimization with Conditional Value-at-Risk", arXiv:2510.15251,
   https://arxiv.org/abs/2510.15251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Day-Ahead Risk-Averse Virtual Power Plant Offering Problem

This module formalizes the day-ahead risk-averse offering problem of a virtual power plant (VPP)
aggregating renewable energy sources and energy storage facilities under market price and net-load
uncertainty, together with its two-stage scenario-based stochastic optimization (SBSO-CVaR)
objective, structural properties, Section IV.A numerical setup, and an explicit source erratum
concerning the printed state-of-charge dynamics equation. All results are proved under standard
Lean axioms.

## Main declarations

- `VirtualPowerPlant`, `IsWellPosedVPP`, `VPPScenario`, `VPPRecourse`: physical and market
  parameters, uncertainty realizations, and second-stage operational recourse variables over a
  discrete horizon $T$.
- `VPPRecourseFeasible`, `VPPFeasible`: per-scenario and all-scenario operational feasibility
  (state-of-charge dynamics, cyclic energy balance, storage charge/discharge complementarity,
  power exchange limits, renewable dispatch limits, nodal power balance, and intraday balancing
  complementarity).
- `vppScenarioCost`, `vppScenarioCost_eq_base_add_imbalancePenalty`: scenario-specific economic
  cost and its decomposition into day-ahead base energy cost and intraday balancing friction.
- `vppRecourseFeasible_complementarity`, `soc_telescope`, `vppRecourseFeasible_soc_last_eq_init`,
  `soc_last_eq_zero_iff_energy_balance`: storage/balancing mutual exclusivity and exact
  state-of-charge telescoping equivalence.
- `vppObjective`, `vppObjective_eq_expectation_add_finCVaR`,
  `vppObjective_eq_sInf_rockafellarUryasev`: risk-averse VPP offering objective and exact
  equivalence with expected recourse plus `ProbabilityTheory.finCVaR` and the Rockafellar--Uryasev
  variational formulation.
- `sectionIVVPP`, `sectionIVAlpha`, `sectionIVLambda`, `isWellPosedVPP_sectionIV`,
  `sectionIV_feasible_and_cvar_witness`: Section IV.A specialization ($T = 96$,
  $\Delta t = 1/4\text{ h}$, $200\text{ kW} / 400\text{ kWh}$ storage,
  $\eta^{\mathrm{c}} = \eta^{\mathrm{d}} = 0.95$, $\alpha = 0.95$, $\lambda = 0.5$) with an explicit
  non-degenerate feasible two-scenario witness exhibiting active charging, discharging,
  upward/downward balancing, and strict $\mathrm{VaR} < \mathbb{E}[C] < \mathrm{CVaR}$ risk
  separation.
- `PrintedVPPSoCDynamics`, `printedVPPSoCDynamics_discrepancy`: formalization of the printed
  state-of-charge discrepancy and a concrete Section IV.A counterexample.

## Source correspondence

Corresponds to `pscc2026.tex`:
- Section III, `\eqref{problem}`,
  `\eqref{obj_all}`--`\eqref{PEX_state}`: VPP day-ahead offering formulation, constraints, and
  risk-averse objective.
- Section IV.A: numerical setup ($T = 96$, $\Delta t = 15\text{ min}$,
  $1000\text{ kW}$ wind, $200\text{ kW}$ / $2\text{ h}$ storage, initial $\mathrm{SoC} = 0.5$,
  $\eta^{\mathrm{c}} = \eta^{\mathrm{d}} = 0.95$, $\lambda = 0.5$, $\alpha = 0.95$).

## Formalization Notes

- In `pscc2026.tex` (Section III, Eq. `\eqref{SoC0_N}`, line 900),
  the state-of-charge recurrence prints the scalar factor `t` instead of the step duration
  `\Delta t`:
  $SoC_{i,t+1} = SoC_{i,t} + t(P_{i,t}^{\mathrm{E,c}}\eta^{\mathrm{c}} -
  P_{i,t}^{\mathrm{E,d}}/\eta^{\mathrm{d}})/E$.
  Under the paper's 1-based indexing $t \in \{1, \dots, T\}$ and Section IV.A parameters, any
  schedule satisfying `\eqref{ES_ch_dis}` with nontrivial charging and discharging at distinct
  time periods violates the cyclic terminal condition $SoC_{i,T} = SoC_{i,0}$ and can exceed the
  $[0, 1]$ state-of-charge limits under the literal printed `t` factor
  (`printedVPPSoCDynamics_discrepancy`). `VPPRecourseFeasible` uses the dimensionally consistent
  step duration `p.dt` ($\Delta t$), matching `\eqref{ES_ch_dis}` via `soc_telescope`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2510_15251

/-! ### 1. VPP Parameters, Scenarios, and Decision Variables -/

section VPPStructures

/-- Physical and market parameters for the day-ahead VPP offering problem over a horizon of `T`
time steps. -/
@[ext]
structure VirtualPowerPlant (T : ℕ) where
  /-- Time step duration $\Delta t$ (in hours). -/
  dt : ℝ
  /-- Energy storage energy capacity $E$ (in kWh). -/
  esEnergyCap : ℝ
  /-- Energy storage charging efficiency $\eta^{\mathrm{c}}$. -/
  etaC : ℝ
  /-- Energy storage discharging efficiency $\eta^{\mathrm{d}}$. -/
  etaD : ℝ
  /-- Energy storage rated charging/discharging power $\overline{P^{\mathrm{E}}}$ (in kW). -/
  esMaxPower : ℝ
  /-- Minimum allowed state of charge $\underline{\mathrm{SoC}}$. -/
  socMin : ℝ
  /-- Maximum allowed state of charge $\overline{\mathrm{SoC}}$. -/
  socMax : ℝ
  /-- Initial state of charge $\mathrm{SoC}_{0}$. -/
  socInit : ℝ
  /-- Maximum power exchange with the upper grid $\overline{P}^{\mathrm{T}}_t$ at step $t$
  (in kW). -/
  gridMaxPower : Fin T → ℝ
  /-- Maximum upward intraday balancing power $\overline{P}^{\mathrm{T+}}$ (in kW). -/
  balUpMax : ℝ
  /-- Maximum downward intraday balancing power $\overline{P}^{\mathrm{T-}}$ (in kW). -/
  balDownMax : ℝ

/-- Well-posedness conditions for VPP parameters: strictly positive step duration, capacity, and
efficiencies bounded by `1`, nonnegative power limits, and an initial state of charge within
bounds. -/
def IsWellPosedVPP {T : ℕ} (p : VirtualPowerPlant T) : Prop :=
  0 < p.dt ∧ 0 < p.esEnergyCap ∧ 0 < p.etaC ∧ p.etaC ≤ 1 ∧ 0 < p.etaD ∧ p.etaD ≤ 1 ∧
    0 ≤ p.esMaxPower ∧ p.socMin ≤ p.socInit ∧ p.socInit ≤ p.socMax ∧
    (∀ t : Fin T, 0 ≤ p.gridMaxPower t) ∧ 0 ≤ p.balUpMax ∧ 0 ≤ p.balDownMax

/-- Unfolding formula for `IsWellPosedVPP`. -/
lemma isWellPosedVPP_def {T : ℕ} (p : VirtualPowerPlant T) :
    IsWellPosedVPP p =
      (0 < p.dt ∧ 0 < p.esEnergyCap ∧ 0 < p.etaC ∧ p.etaC ≤ 1 ∧ 0 < p.etaD ∧ p.etaD ≤ 1 ∧
        0 ≤ p.esMaxPower ∧ p.socMin ≤ p.socInit ∧ p.socInit ≤ p.socMax ∧
        (∀ t : Fin T, 0 ≤ p.gridMaxPower t) ∧ 0 ≤ p.balUpMax ∧ 0 ≤ p.balDownMax) :=
  rfl

/-- Characterization of `IsWellPosedVPP`. -/
@[simp, grind =]
lemma isWellPosedVPP_iff {T : ℕ} {p : VirtualPowerPlant T} :
    IsWellPosedVPP p ↔
      0 < p.dt ∧ 0 < p.esEnergyCap ∧ 0 < p.etaC ∧ p.etaC ≤ 1 ∧ 0 < p.etaD ∧ p.etaD ≤ 1 ∧
        0 ≤ p.esMaxPower ∧ p.socMin ≤ p.socInit ∧ p.socInit ≤ p.socMax ∧
        (∀ t : Fin T, 0 ≤ p.gridMaxPower t) ∧ 0 ≤ p.balUpMax ∧ 0 ≤ p.balDownMax :=
  Iff.rfl

/-- Single uncertainty scenario over `T` steps, specifying market price, load demand, and available
renewable power. -/
@[ext]
structure VPPScenario (T : ℕ) where
  /-- Day-ahead market price $\pi^{\mathrm{T}}_t$ at step $t$. -/
  price : Fin T → ℝ
  /-- Load demand $P^{\mathrm{L}}_t$ at step $t$ (in kW). -/
  load : Fin T → ℝ
  /-- Available renewable power $P^{\mathrm{R}}_t$ at step $t$ (in kW). -/
  windAvail : Fin T → ℝ

/-- Net load demand $P^{\mathrm{L}}_t - P^{\mathrm{R}}_t$ in scenario `ξ` at step `t`. -/
def VPPScenario.netLoad {T : ℕ} (ξ : VPPScenario T) (t : Fin T) : ℝ :=
  ξ.load t - ξ.windAvail t

/-- Unfolding formula for `VPPScenario.netLoad`. -/
lemma VPPScenario.netLoad_def {T : ℕ} (ξ : VPPScenario T) (t : Fin T) :
    ξ.netLoad t = ξ.load t - ξ.windAvail t :=
  rfl

/-- Pointwise evaluation of `VPPScenario.netLoad`. -/
@[simp, grind =]
lemma VPPScenario.netLoad_apply {T : ℕ} (ξ : VPPScenario T) (t : Fin T) :
    ξ.netLoad t = ξ.load t - ξ.windAvail t :=
  rfl

/-- Second-stage scenario-dependent operational recourse variables for a single scenario over `T`
time steps. -/
@[ext]
structure VPPRecourse (T : ℕ) where
  /-- Upward intraday balancing power $P^{\mathrm{T+}}_{t}$ bought to cover deficits (in kW). -/
  balUp : Fin T → ℝ
  /-- Downward intraday balancing power $P^{\mathrm{T-}}_{t}$ sold for surpluses (in kW). -/
  balDown : Fin T → ℝ
  /-- Energy storage charging power $P^{\mathrm{E,c}}_{t}$ (in kW). -/
  charge : Fin T → ℝ
  /-- Energy storage discharging power $P^{\mathrm{E,d}}_{t}$ (in kW). -/
  discharge : Fin T → ℝ
  /-- Utilized renewable generation $P^{\mathrm{R,u}}_{t}$ (in kW). -/
  windDispatch : Fin T → ℝ
  /-- Energy storage state of charge $\mathrm{SoC}_{t}$ at step boundaries $0, \dots, T$. -/
  soc : Fin (T + 1) → ℝ
  /-- Binary indicator $D^{\mathrm{E}}_{t} \in \{0, 1\}$ enabling storage discharging at step
  $t$. -/
  binES : Fin T → ℝ
  /-- Binary indicator $D^{\mathrm{T}}_{t} \in \{0, 1\}$ enabling upward balancing at step $t$. -/
  binBal : Fin T → ℝ

end VPPStructures

/-! ### 2. Feasibility, Complementarity, and SoC Telescoping -/

section VPPFeasibility

variable {T : ℕ}

/-- Operational feasibility of a second-stage recourse schedule `y` under parameters `p`, scenario
`ξ`, and first-stage day-ahead power trading `daTrade`. Uses the physical step duration `p.dt` in
the state-of-charge recurrence. -/
def VPPRecourseFeasible (p : VirtualPowerPlant T) (ξ : VPPScenario T)
    (daTrade : Fin T → ℝ) (y : VPPRecourse T) : Prop :=
  y.soc 0 = p.socInit ∧
  (∀ t : Fin T,
    y.soc t.succ = y.soc t.castSucc +
      p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap) ∧
  (∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt = 0) ∧
  (∀ t : Fin T, 0 ≤ y.charge t ∧ y.charge t ≤ (1 - y.binES t) * p.esMaxPower) ∧
  (∀ t : Fin T, 0 ≤ y.discharge t ∧ y.discharge t ≤ y.binES t * p.esMaxPower) ∧
  (∀ t : Fin (T + 1), p.socMin ≤ y.soc t ∧ y.soc t ≤ p.socMax) ∧
  (∀ t : Fin T, daTrade t ≤ p.gridMaxPower t) ∧
  (∀ t : Fin T,
    -p.gridMaxPower t ≤ daTrade t + y.balUp t - y.balDown t ∧
    daTrade t + y.balUp t - y.balDown t ≤ p.gridMaxPower t) ∧
  (∀ t : Fin T, 0 ≤ y.windDispatch t ∧ y.windDispatch t ≤ ξ.windAvail t) ∧
  (∀ t : Fin T,
    -y.windDispatch t + ξ.load t + y.charge t - y.discharge t =
      daTrade t + y.balUp t - y.balDown t) ∧
  (∀ t : Fin T, 0 ≤ y.balUp t ∧ y.balUp t ≤ y.binBal t * p.balUpMax) ∧
  (∀ t : Fin T, 0 ≤ y.balDown t ∧ y.balDown t ≤ (1 - y.binBal t) * p.balDownMax) ∧
  (∀ t : Fin T, Optimization.IsBinary (y.binES t) ∧ Optimization.IsBinary (y.binBal t))

/-- Unfolding formula for `VPPRecourseFeasible`. -/
lemma vppRecourseFeasible_def (p : VirtualPowerPlant T) (ξ : VPPScenario T)
    (daTrade : Fin T → ℝ) (y : VPPRecourse T) :
    VPPRecourseFeasible p ξ daTrade y =
      (y.soc 0 = p.socInit ∧
      (∀ t : Fin T,
        y.soc t.succ = y.soc t.castSucc +
          p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap) ∧
      (∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt = 0) ∧
      (∀ t : Fin T, 0 ≤ y.charge t ∧ y.charge t ≤ (1 - y.binES t) * p.esMaxPower) ∧
      (∀ t : Fin T, 0 ≤ y.discharge t ∧ y.discharge t ≤ y.binES t * p.esMaxPower) ∧
      (∀ t : Fin (T + 1), p.socMin ≤ y.soc t ∧ y.soc t ≤ p.socMax) ∧
      (∀ t : Fin T, daTrade t ≤ p.gridMaxPower t) ∧
      (∀ t : Fin T,
        -p.gridMaxPower t ≤ daTrade t + y.balUp t - y.balDown t ∧
        daTrade t + y.balUp t - y.balDown t ≤ p.gridMaxPower t) ∧
      (∀ t : Fin T, 0 ≤ y.windDispatch t ∧ y.windDispatch t ≤ ξ.windAvail t) ∧
      (∀ t : Fin T,
        -y.windDispatch t + ξ.load t + y.charge t - y.discharge t =
          daTrade t + y.balUp t - y.balDown t) ∧
      (∀ t : Fin T, 0 ≤ y.balUp t ∧ y.balUp t ≤ y.binBal t * p.balUpMax) ∧
      (∀ t : Fin T, 0 ≤ y.balDown t ∧ y.balDown t ≤ (1 - y.binBal t) * p.balDownMax) ∧
      (∀ t : Fin T, Optimization.IsBinary (y.binES t) ∧ Optimization.IsBinary (y.binBal t))) :=
  rfl

/-- Characterization of `VPPRecourseFeasible`. -/
@[grind =]
lemma vppRecourseFeasible_iff {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} :
    VPPRecourseFeasible p ξ daTrade y ↔
      y.soc 0 = p.socInit ∧
      (∀ t : Fin T,
        y.soc t.succ = y.soc t.castSucc +
          p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap) ∧
      (∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt = 0) ∧
      (∀ t : Fin T, 0 ≤ y.charge t ∧ y.charge t ≤ (1 - y.binES t) * p.esMaxPower) ∧
      (∀ t : Fin T, 0 ≤ y.discharge t ∧ y.discharge t ≤ y.binES t * p.esMaxPower) ∧
      (∀ t : Fin (T + 1), p.socMin ≤ y.soc t ∧ y.soc t ≤ p.socMax) ∧
      (∀ t : Fin T, daTrade t ≤ p.gridMaxPower t) ∧
      (∀ t : Fin T,
        -p.gridMaxPower t ≤ daTrade t + y.balUp t - y.balDown t ∧
        daTrade t + y.balUp t - y.balDown t ≤ p.gridMaxPower t) ∧
      (∀ t : Fin T, 0 ≤ y.windDispatch t ∧ y.windDispatch t ≤ ξ.windAvail t) ∧
      (∀ t : Fin T,
        -y.windDispatch t + ξ.load t + y.charge t - y.discharge t =
          daTrade t + y.balUp t - y.balDown t) ∧
      (∀ t : Fin T, 0 ≤ y.balUp t ∧ y.balUp t ≤ y.binBal t * p.balUpMax) ∧
      (∀ t : Fin T, 0 ≤ y.balDown t ∧ y.balDown t ≤ (1 - y.binBal t) * p.balDownMax) ∧
      (∀ t : Fin T, Optimization.IsBinary (y.binES t) ∧ Optimization.IsBinary (y.binBal t)) :=
  Iff.rfl

/-- Initial state-of-charge projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.soc_zero {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y) :
    y.soc 0 = p.socInit :=
  hy.1

/-- State-of-charge recurrence projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.soc_succ {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    y.soc t.succ = y.soc t.castSucc +
      p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap :=
  hy.2.1 t

/-- Cyclic storage energy balance projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.energy_balance {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y) :
    ∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt = 0 :=
  hy.2.2.1

/-- Charging power bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.charge_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    0 ≤ y.charge t ∧ y.charge t ≤ (1 - y.binES t) * p.esMaxPower :=
  hy.2.2.2.1 t

/-- Discharging power bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.discharge_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    0 ≤ y.discharge t ∧ y.discharge t ≤ y.binES t * p.esMaxPower :=
  hy.2.2.2.2.1 t

/-- State-of-charge interval bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.soc_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin (T + 1)) :
    p.socMin ≤ y.soc t ∧ y.soc t ≤ p.socMax :=
  hy.2.2.2.2.2.1 t

/-- Day-ahead trading upper bound projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.daTrade_le {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    daTrade t ≤ p.gridMaxPower t :=
  hy.2.2.2.2.2.2.1 t

/-- Total grid power exchange bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.exchange_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    -p.gridMaxPower t ≤ daTrade t + y.balUp t - y.balDown t ∧
      daTrade t + y.balUp t - y.balDown t ≤ p.gridMaxPower t :=
  hy.2.2.2.2.2.2.2.1 t

/-- Renewable dispatch bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.wind_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    0 ≤ y.windDispatch t ∧ y.windDispatch t ≤ ξ.windAvail t :=
  hy.2.2.2.2.2.2.2.2.1 t

/-- Nodal power balance equation projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.power_balance {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    -y.windDispatch t + ξ.load t + y.charge t - y.discharge t =
      daTrade t + y.balUp t - y.balDown t :=
  hy.2.2.2.2.2.2.2.2.2.1 t

/-- Upward balancing power bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.balUp_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    0 ≤ y.balUp t ∧ y.balUp t ≤ y.binBal t * p.balUpMax :=
  hy.2.2.2.2.2.2.2.2.2.2.1 t

/-- Downward balancing power bounds projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.balDown_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    0 ≤ y.balDown t ∧ y.balDown t ≤ (1 - y.binBal t) * p.balDownMax :=
  hy.2.2.2.2.2.2.2.2.2.2.2.1 t

/-- Binary storage mode indicator projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.binES_isBinary {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    Optimization.IsBinary (y.binES t) :=
  (hy.2.2.2.2.2.2.2.2.2.2.2.2 t).1

/-- Binary balancing mode indicator projection from `VPPRecourseFeasible`. -/
lemma VPPRecourseFeasible.binBal_isBinary {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T} (hy : VPPRecourseFeasible p ξ daTrade y)
    (t : Fin T) :
    Optimization.IsBinary (y.binBal t) :=
  (hy.2.2.2.2.2.2.2.2.2.2.2.2 t).2

/-- Full feasibility across `N` scenarios `ξ : Fin N → VPPScenario T` for a first-stage day-ahead
decision `daTrade` and scenario-indexed recourse schedules `y`. -/
def VPPFeasible {N : ℕ} (p : VirtualPowerPlant T) (ξ : Fin N → VPPScenario T)
    (daTrade : Fin T → ℝ) (y : Fin N → VPPRecourse T) : Prop :=
  ∀ i : Fin N, VPPRecourseFeasible p (ξ i) daTrade (y i)

/-- Unfolding formula for `VPPFeasible`. -/
lemma vppFeasible_def {N : ℕ} (p : VirtualPowerPlant T) (ξ : Fin N → VPPScenario T)
    (daTrade : Fin T → ℝ) (y : Fin N → VPPRecourse T) :
    VPPFeasible p ξ daTrade y = ∀ i : Fin N, VPPRecourseFeasible p (ξ i) daTrade (y i) :=
  rfl

/-- Characterization of `VPPFeasible`. -/
@[simp, grind =]
lemma vppFeasible_iff {N : ℕ} {p : VirtualPowerPlant T} {ξ : Fin N → VPPScenario T}
    {daTrade : Fin T → ℝ} {y : Fin N → VPPRecourse T} :
    VPPFeasible p ξ daTrade y ↔ ∀ i : Fin N, VPPRecourseFeasible p (ξ i) daTrade (y i) :=
  Iff.rfl

/-- Mutual exclusivity of storage charging/discharging and upward/downward intraday balancing for
any feasible recourse schedule. -/
theorem vppRecourseFeasible_complementarity {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T}
    (hy : VPPRecourseFeasible p ξ daTrade y) (t : Fin T) :
    y.charge t * y.discharge t = 0 ∧ y.balUp t * y.balDown t = 0 := by
  refine ⟨?_, ?_⟩
  · rcases (Optimization.isBinary_iff (y.binES t)).mp (hy.binES_isBinary t) with h0 | h1
    · have hle : y.discharge t ≤ 0 := by
        simpa [h0] using (hy.discharge_bounds t).2
      have hdis : y.discharge t = 0 := le_antisymm hle (hy.discharge_bounds t).1
      rw [hdis, mul_zero]
    · have hle : y.charge t ≤ 0 := by
        simpa [h1] using (hy.charge_bounds t).2
      have hchg : y.charge t = 0 := le_antisymm hle (hy.charge_bounds t).1
      rw [hchg, zero_mul]
  · rcases (Optimization.isBinary_iff (y.binBal t)).mp (hy.binBal_isBinary t) with h0 | h1
    · have hle : y.balUp t ≤ 0 := by
        simpa [h0] using (hy.balUp_bounds t).2
      have hup : y.balUp t = 0 := le_antisymm hle (hy.balUp_bounds t).1
      rw [hup, zero_mul]
    · have hle : y.balDown t ≤ 0 := by
        simpa [h1] using (hy.balDown_bounds t).2
      have hdn : y.balDown t = 0 := le_antisymm hle (hy.balDown_bounds t).1
      rw [hdn, mul_zero]

/-- Uniform box bounds on charging, discharging, and upward/downward balancing powers implied by
`VPPRecourseFeasible` when the corresponding parameter bounds are nonnegative. -/
theorem vppRecourseFeasible_power_bounds {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T}
    (hy : VPPRecourseFeasible p ξ daTrade y)
    (hE : 0 ≤ p.esMaxPower) (hUp : 0 ≤ p.balUpMax) (hDn : 0 ≤ p.balDownMax) (t : Fin T) :
    y.charge t ≤ p.esMaxPower ∧ y.discharge t ≤ p.esMaxPower ∧
      y.balUp t ≤ p.balUpMax ∧ y.balDown t ≤ p.balDownMax := by
  have hES := (Optimization.isBinary_iff (y.binES t)).mp (hy.binES_isBinary t)
  have hBal := (Optimization.isBinary_iff (y.binBal t)).mp (hy.binBal_isBinary t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hy.charge_bounds t).2.trans ?_
    rcases hES with h0 | h1
    · simp [h0]
    · simp [h1, hE]
  · refine (hy.discharge_bounds t).2.trans ?_
    rcases hES with h0 | h1
    · simp [h0, hE]
    · simp [h1]
  · refine (hy.balUp_bounds t).2.trans ?_
    rcases hBal with h0 | h1
    · simp [h0, hUp]
    · simp [h1]
  · refine (hy.balDown_bounds t).2.trans ?_
    rcases hBal with h0 | h1
    · simp [h0]
    · simp [h1, hDn]

private lemma sum_succ_sub_castSucc (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change ∑ t : Fin m, ((fun j : Fin (m + 1) ↦ f j.castSucc) t.succ -
        (fun j : Fin (m + 1) ↦ f j.castSucc) t.castSucc) +
      (f (Fin.last m).succ - f (Fin.last m).castSucc) = f (Fin.last (m + 1)) - f 0
    rw [ih (fun j ↦ f j.castSucc)]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := by
      ext
      simp
    have h0 : Fin.castSucc (0 : Fin (m + 1)) = 0 := by
      ext
      simp
    rw [h2, h0]
    ring

/-- Telescoping identity for the physical state-of-charge recurrence: the total SoC change from step
`0` to `T` equals the net time-weighted energy change divided by `p.esEnergyCap`. -/
theorem soc_telescope (p : VirtualPowerPlant T) (y : VPPRecourse T)
    (hdyn : ∀ t : Fin T,
      y.soc t.succ = y.soc t.castSucc +
        p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap) :
    y.soc (Fin.last T) - y.soc 0 =
      (∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt) / p.esEnergyCap := by
  rw [← sum_succ_sub_castSucc T y.soc]
  have hterm : ∀ t : Fin T,
      y.soc t.succ - y.soc t.castSucc =
        ((y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt) / p.esEnergyCap := fun t ↦ by
    rw [hdyn t]
    ring
  simp_rw [hterm, ← Finset.sum_div]

/-- Every feasible recourse schedule returns to its initial state of charge at the terminal step
`Fin.last T`. -/
theorem vppRecourseFeasible_soc_last_eq_init {p : VirtualPowerPlant T} {ξ : VPPScenario T}
    {daTrade : Fin T → ℝ} {y : VPPRecourse T}
    (hy : VPPRecourseFeasible p ξ daTrade y) :
    y.soc (Fin.last T) = p.socInit := by
  have htel := soc_telescope p y hy.soc_succ
  rw [hy.energy_balance, zero_div, sub_eq_zero, hy.soc_zero] at htel
  exact htel

/-- Under nonzero storage energy capacity and the physical state-of-charge recurrence, cyclic
equality `y.soc (Fin.last T) = y.soc 0` is equivalent to the net cyclic energy balance
constraint. -/
theorem soc_last_eq_zero_iff_energy_balance (p : VirtualPowerPlant T) (y : VPPRecourse T)
    (hdyn : ∀ t : Fin T,
      y.soc t.succ = y.soc t.castSucc +
        p.dt * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap)
    (hE : p.esEnergyCap ≠ 0) :
    y.soc (Fin.last T) = y.soc 0 ↔
      ∑ t : Fin T, (y.charge t * p.etaC - y.discharge t / p.etaD) * p.dt = 0 := by
  have htel := soc_telescope p y hdyn
  rw [← sub_eq_zero, htel, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hE, fun h ↦ Or.inl h⟩

end VPPFeasibility

/-! ### 3. Economic Cost, VPP Objective, and CVaR Equivalences -/

section VPPObjective

/-- Scenario-specific economic cost of the VPP under day-ahead trading `daTrade`, scenario `ξ`,
and operational recourse `y`: day-ahead energy cost plus intraday upward purchase cost (at `1.3`
times market price) minus downward sales revenue (at `0.7` times market price). -/
noncomputable def vppScenarioCost {T : ℕ} (p : VirtualPowerPlant T) (ξ : VPPScenario T)
    (daTrade : Fin T → ℝ) (y : VPPRecourse T) : ℝ :=
  p.dt * ∑ t : Fin T,
    (ξ.price t * daTrade t + (13 / 10 : ℝ) * ξ.price t * y.balUp t -
      (7 / 10 : ℝ) * ξ.price t * y.balDown t)

/-- Unfolding formula for `vppScenarioCost`. -/
lemma vppScenarioCost_def {T : ℕ} (p : VirtualPowerPlant T) (ξ : VPPScenario T)
    (daTrade : Fin T → ℝ) (y : VPPRecourse T) :
    vppScenarioCost p ξ daTrade y =
      p.dt * ∑ t : Fin T,
        (ξ.price t * daTrade t + (13 / 10 : ℝ) * ξ.price t * y.balUp t -
          (7 / 10 : ℝ) * ξ.price t * y.balDown t) :=
  rfl

/-- Pointwise evaluation formula for `vppScenarioCost`. -/
@[simp, grind =]
lemma vppScenarioCost_apply {T : ℕ} (p : VirtualPowerPlant T) (ξ : VPPScenario T)
    (daTrade : Fin T → ℝ) (y : VPPRecourse T) :
    vppScenarioCost p ξ daTrade y =
      p.dt * ∑ t : Fin T,
        (ξ.price t * daTrade t + (13 / 10 : ℝ) * ξ.price t * y.balUp t -
          (7 / 10 : ℝ) * ξ.price t * y.balDown t) :=
  rfl

/-- Under `VPPRecourseFeasible`, `vppScenarioCost` decomposes into the net energy cost settled at
the day-ahead price plus the `0.3` per-unit intraday balancing friction penalty. -/
theorem vppScenarioCost_eq_base_add_imbalancePenalty {T : ℕ} {p : VirtualPowerPlant T}
    {ξ : VPPScenario T} {daTrade : Fin T → ℝ} {y : VPPRecourse T}
    (hy : VPPRecourseFeasible p ξ daTrade y) :
    vppScenarioCost p ξ daTrade y =
      p.dt * ∑ t : Fin T,
          ξ.price t * (-y.windDispatch t + ξ.load t + y.charge t - y.discharge t) +
        (3 / 10 : ℝ) * p.dt * ∑ t : Fin T, ξ.price t * (y.balUp t + y.balDown t) := by
  rw [vppScenarioCost_def]
  have hpt : ∀ t : Fin T,
      ξ.price t * daTrade t + (13 / 10 : ℝ) * ξ.price t * y.balUp t -
          (7 / 10 : ℝ) * ξ.price t * y.balDown t =
        ξ.price t * (-y.windDispatch t + ξ.load t + y.charge t - y.discharge t) +
          (3 / 10 : ℝ) * (ξ.price t * (y.balUp t + y.balDown t)) := fun t ↦ by
    rw [hy.power_balance t]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Risk-averse day-ahead VPP offering objective combining expected scenario cost with
`lam`-weighted discrete CVaR at confidence level `α`, expressed directly via
`ProbabilityTheory.finVaR`. -/
noncomputable def vppObjective {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α lam : ℝ) (daTrade : Fin T → ℝ)
    (y : Fin N → VPPRecourse T) : ℝ :=
  let C : Fin N → ℝ := fun i ↦ vppScenarioCost p (ξ i) daTrade (y i)
  ∑ i : Fin N, γ i * C i +
    lam * (ProbabilityTheory.finVaR γ α C +
      (1 - α)⁻¹ * ∑ i : Fin N, γ i * max (C i - ProbabilityTheory.finVaR γ α C) 0)

/-- Unfolding formula for `vppObjective`. -/
lemma vppObjective_def {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α lam : ℝ) (daTrade : Fin T → ℝ)
    (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade y =
      ∑ i : Fin N, γ i * vppScenarioCost p (ξ i) daTrade (y i) +
        lam * (ProbabilityTheory.finVaR γ α (fun i ↦ vppScenarioCost p (ξ i) daTrade (y i)) +
          (1 - α)⁻¹ * ∑ i : Fin N,
            γ i * max (vppScenarioCost p (ξ i) daTrade (y i) -
              ProbabilityTheory.finVaR γ α (fun i ↦ vppScenarioCost p (ξ i) daTrade (y i))) 0) :=
  rfl

/-- Evaluation formula for `vppObjective`. -/
@[simp, grind =]
lemma vppObjective_apply {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α lam : ℝ) (daTrade : Fin T → ℝ)
    (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade y =
      ∑ i : Fin N, γ i * vppScenarioCost p (ξ i) daTrade (y i) +
        lam * (ProbabilityTheory.finVaR γ α (fun i ↦ vppScenarioCost p (ξ i) daTrade (y i)) +
          (1 - α)⁻¹ * ∑ i : Fin N,
            γ i * max (vppScenarioCost p (ξ i) daTrade (y i) -
              ProbabilityTheory.finVaR γ α (fun i ↦ vppScenarioCost p (ξ i) daTrade (y i))) 0) :=
  rfl

/-- At `lam = 0`, `vppObjective` reduces to the risk-neutral expected scenario cost. -/
@[grind =]
theorem vppObjective_zero_lam {N T : ℕ} (p : VirtualPowerPlant T) (γ : Fin N → ℝ)
    (ξ : Fin N → VPPScenario T) (α : ℝ) (daTrade : Fin T → ℝ)
    (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α 0 daTrade y =
      Optimization.recourseObjective γ (fun i z ↦ vppScenarioCost p (ξ i) z (y i)) daTrade := by
  rw [vppObjective_def, Optimization.recourseObjective_apply, zero_mul, add_zero]

/-- For `α ∈ (0, 1)` and nonempty scenario count `N ≠ 0`, `vppObjective` equals the sum of
`Optimization.recourseObjective` and `lam * ProbabilityTheory.finCVaR`. -/
theorem vppObjective_eq_expectation_add_finCVaR {N T : ℕ} [NeZero N]
    (p : VirtualPowerPlant T) (γ : Fin N → ℝ) (ξ : Fin N → VPPScenario T)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ)
    (daTrade : Fin T → ℝ) (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade y =
      Optimization.recourseObjective γ (fun i z ↦ vppScenarioCost p (ξ i) z (y i)) daTrade +
        lam * ProbabilityTheory.finCVaR γ α (fun i ↦ vppScenarioCost p (ξ i) daTrade (y i)) := by
  rw [vppObjective_def, Optimization.recourseObjective_apply,
    ProbabilityTheory.finCVaR_of_mem_Ioo γ hα]

private lemma bddBelow_rockafellarUryasev_range {N : ℕ} [NeZero N] {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (C : Fin N → ℝ) :
    BddBelow (Set.range fun v : ℝ ↦
      v + (1 - α)⁻¹ * ∑ i : Fin N, γ i * max (C i - v) 0) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty C, ?_⟩
  rintro _ ⟨v, rfl⟩
  set m := Finset.univ.inf' Finset.univ_nonempty C
  have hinv_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα.2)
  have h1_le_inv : 1 ≤ (1 - α)⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr hα.2)]
    linarith [hα.1]
  rcases le_total m v with hmv | hvm
  · have hsum_nn : 0 ≤ ∑ i : Fin N, γ i * max (C i - v) 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ.nonneg i) (le_max_right _ _)
    nlinarith [mul_nonneg hinv_pos.le hsum_nn]
  · have hsum_ge : m - v ≤ ∑ i : Fin N, γ i * max (C i - v) 0 := by
      calc m - v = (∑ i : Fin N, γ i) * (m - v) := by rw [hγ.sum_eq_one, one_mul]
        _ = ∑ i : Fin N, γ i * (m - v) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin N, γ i * max (C i - v) 0 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (le_max_of_le_left (sub_le_sub_right (Finset.inf'_le C (Finset.mem_univ i)) v))
              (hγ.nonneg i)
    have hmv_nn : 0 ≤ m - v := sub_nonneg.mpr hvm
    have hmul : m - v ≤ (1 - α)⁻¹ * ∑ i : Fin N, γ i * max (C i - v) 0 :=
      calc m - v = 1 * (m - v) := (one_mul _).symm
        _ ≤ (1 - α)⁻¹ * (m - v) := mul_le_mul_of_nonneg_right h1_le_inv hmv_nn
        _ ≤ (1 - α)⁻¹ * ∑ i : Fin N, γ i * max (C i - v) 0 :=
            mul_le_mul_of_nonneg_left hsum_ge hinv_pos.le
    linarith

/-- Variational Rockafellar--Uryasev characterization of `vppObjective` under valid probability
weights `Optimization.IsProbWeights γ`, confidence level `α ∈ (0, 1)`, and risk aversion
`0 ≤ lam`. -/
theorem vppObjective_eq_sInf_rockafellarUryasev {N T : ℕ} [NeZero N]
    (p : VirtualPowerPlant T) {γ : Fin N → ℝ} (hγ : Optimization.IsProbWeights γ)
    (ξ : Fin N → VPPScenario T) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (daTrade : Fin T → ℝ) (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade y =
      sInf (Set.range fun v : ℝ ↦
        ∑ i : Fin N, γ i * vppScenarioCost p (ξ i) daTrade (y i) +
          lam * (v + (1 - α)⁻¹ *
            ∑ i : Fin N, γ i * max (vppScenarioCost p (ξ i) daTrade (y i) - v) 0)) := by
  let C : Fin N → ℝ := fun i ↦ vppScenarioCost p (ξ i) daTrade (y i)
  let μ : ℝ := ∑ i : Fin N, γ i * C i
  let g : ℝ → ℝ := fun v ↦ v + (1 - α)⁻¹ * ∑ i : Fin N, γ i * max (C i - v) 0
  have hγ_dist : ProbabilityTheory.IsProbDist γ :=
    ProbabilityTheory.isProbDist_iff.mpr ((Optimization.isProbWeights_iff).mp hγ)
  rw [vppObjective_eq_expectation_add_finCVaR p γ ξ hα lam daTrade y,
    Optimization.recourseObjective_apply,
    ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hγ_dist hα C]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [zero_mul, add_zero]
    have hrange : (Set.range fun _ : ℝ ↦ μ) = {μ} := by
      ext x
      simp
    rw [hrange, csInf_singleton]
  · have hbdd_g : BddBelow (Set.range g) := bddBelow_rockafellarUryasev_range hγ_dist hα C
    have hbdd_f : BddBelow (Set.range fun v : ℝ ↦ μ + lam * g v) := by
      obtain ⟨m, hm⟩ := hbdd_g
      refine ⟨μ + lam * m, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hm ⟨v, rfl⟩) hlam_pos.le) μ
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨v, rfl⟩
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (csInf_le hbdd_g ⟨v, rfl⟩) hlam_pos.le) μ
    · have hle_g : (sInf (Set.range fun v : ℝ ↦ μ + lam * g v) - μ) / lam ≤ sInf (Set.range g) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨v, rfl⟩
        rw [div_le_iff₀ hlam_pos]
        have hcs := csInf_le hbdd_f ⟨v, rfl⟩
        linarith [mul_comm (g v) lam]
      have hmul := mul_le_mul_of_nonneg_left hle_g hlam_pos.le
      rw [mul_div_cancel₀ _ hlam_pos.ne'] at hmul
      linarith

/-- Variational Rockafellar--Uryasev characterization of `vppObjective` stated directly with
`ProbabilityTheory.IsProbDist γ`. -/
theorem vppObjective_eq_sInf_rockafellarUryasev_of_isProbDist {N T : ℕ} [NeZero N]
    (p : VirtualPowerPlant T) {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    (ξ : Fin N → VPPScenario T) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (daTrade : Fin T → ℝ) (y : Fin N → VPPRecourse T) :
    vppObjective p γ ξ α lam daTrade y =
      sInf (Set.range fun v : ℝ ↦
        ∑ i : Fin N, γ i * vppScenarioCost p (ξ i) daTrade (y i) +
          lam * (v + (1 - α)⁻¹ *
            ∑ i : Fin N, γ i * max (vppScenarioCost p (ξ i) daTrade (y i) - v) 0)) :=
  vppObjective_eq_sInf_rockafellarUryasev p
    ((Optimization.isProbWeights_iff).mpr ((ProbabilityTheory.isProbDist_iff).mp hγ))
    ξ hα hlam daTrade y

end VPPObjective

/-! ### 4. Section IV.A Concrete Setup, Non-Vacuity Witness, and Erratum Counterexample -/

section SectionIVCaseStudy

/-- Concrete `T = 96` VPP parameter configuration: 15-minute steps (`dt = 1/4` h), `200 kW` /
`400 kWh` energy storage with symmetric efficiency `0.95` and initial `SoC = 0.5`, unit SoC bounds
`[0, 1]`, and `1200 kW` grid/balancing exchange limits. -/
noncomputable def sectionIVVPP : VirtualPowerPlant 96 where
  dt := 1 / 4
  esEnergyCap := 400
  etaC := 19 / 20
  etaD := 19 / 20
  esMaxPower := 200
  socMin := 0
  socMax := 1
  socInit := 1 / 2
  gridMaxPower := fun _ ↦ 1200
  balUpMax := 1200
  balDownMax := 1200

/-- Concrete confidence level $\alpha = 19 / 20$ (`0.95`) for the `T = 96` VPP configuration. -/
noncomputable def sectionIVAlpha : ℝ := 19 / 20

/-- Concrete risk-aversion weight $\lambda = 1 / 2$ (`0.5`) for the `T = 96` VPP configuration. -/
noncomputable def sectionIVLambda : ℝ := 1 / 2

/-- Unfolding formula for `sectionIVVPP`. -/
lemma sectionIVVPP_def :
    sectionIVVPP =
      ⟨1 / 4, 400, 19 / 20, 19 / 20, 200, 0, 1, 1 / 2, fun _ ↦ 1200, 1200, 1200⟩ :=
  rfl

/-- Unfolding formula for `sectionIVAlpha`. -/
lemma sectionIVAlpha_def : sectionIVAlpha = 19 / 20 := rfl

/-- Unfolding formula for `sectionIVLambda`. -/
lemma sectionIVLambda_def : sectionIVLambda = 1 / 2 := rfl

/-- The concrete `T = 96` VPP configuration `sectionIVVPP` satisfies `IsWellPosedVPP`. -/
theorem isWellPosedVPP_sectionIV : IsWellPosedVPP sectionIVVPP := by
  rw [isWellPosedVPP_iff]
  dsimp only [sectionIVVPP]
  norm_num

/-- Printed state-of-charge recurrence using the 1-based time index `(t.1 + 1 : ℝ)` in place of
the step duration `p.dt`, matching the literal printed formula in the source formulation. -/
def PrintedVPPSoCDynamics {T : ℕ} (p : VirtualPowerPlant T) (y : VPPRecourse T)
    (soc : Fin (T + 1) → ℝ) : Prop :=
  soc 0 = p.socInit ∧
    ∀ t : Fin T,
      soc t.succ = soc t.castSucc +
        (t.1 + 1 : ℝ) * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap

/-- Unfolding formula for `PrintedVPPSoCDynamics`. -/
lemma printedVPPSoCDynamics_def {T : ℕ} (p : VirtualPowerPlant T) (y : VPPRecourse T)
    (soc : Fin (T + 1) → ℝ) :
    PrintedVPPSoCDynamics p y soc =
      (soc 0 = p.socInit ∧
        ∀ t : Fin T,
          soc t.succ = soc t.castSucc +
            (t.1 + 1 : ℝ) * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap) :=
  rfl

/-- Characterization of `PrintedVPPSoCDynamics`. -/
@[simp, grind =]
lemma printedVPPSoCDynamics_iff {T : ℕ} {p : VirtualPowerPlant T} {y : VPPRecourse T}
    {soc : Fin (T + 1) → ℝ} :
    PrintedVPPSoCDynamics p y soc ↔
      soc 0 = p.socInit ∧
        ∀ t : Fin T,
          soc t.succ = soc t.castSucc +
            (t.1 + 1 : ℝ) * (y.charge t * p.etaC - y.discharge t / p.etaD) / p.esEnergyCap :=
  Iff.rfl

private def t2Idx : Fin 96 := ⟨2, by decide⟩
private def t3Idx : Fin 96 := ⟨3, by decide⟩
private def s3Idx : Fin 97 := ⟨3, by decide⟩

private noncomputable def sectionIVDaTrade : Fin 96 → ℝ := fun _ ↦ 200

private noncomputable def sectionIVScenario0 : VPPScenario 96 where
  price := fun _ ↦ 80
  load := fun _ ↦ 300
  windAvail := fun _ ↦ 200

private noncomputable def sectionIVScenario1 : VPPScenario 96 where
  price := fun _ ↦ 120
  load := fun _ ↦ 600
  windAvail := fun _ ↦ 100

private noncomputable def sectionIVScenarios : Fin 2 → VPPScenario 96
  | 0 => sectionIVScenario0
  | 1 => sectionIVScenario1

private noncomputable def sectionIVRecourse0 : VPPRecourse 96 where
  balUp := fun t ↦ if t = t2Idx then 100 else 0
  balDown := fun t ↦ if t = t2Idx then 0 else if t = t3Idx then 561 / 2 else 100
  charge := fun t ↦ if t = t2Idx then 200 else 0
  discharge := fun t ↦ if t = t3Idx then 361 / 2 else 0
  windDispatch := fun _ ↦ 200
  soc := fun t ↦ if t = s3Idx then 99 / 160 else 1 / 2
  binES := fun t ↦ if t = t3Idx then 1 else 0
  binBal := fun t ↦ if t = t2Idx then 1 else 0

private noncomputable def sectionIVRecourse1 : VPPRecourse 96 where
  balUp := fun _ ↦ 300
  balDown := fun _ ↦ 0
  charge := fun _ ↦ 0
  discharge := fun _ ↦ 0
  windDispatch := fun _ ↦ 100
  soc := fun _ ↦ 1 / 2
  binES := fun _ ↦ 0
  binBal := fun _ ↦ 1

private noncomputable def sectionIVRecourses : Fin 2 → VPPRecourse 96
  | 0 => sectionIVRecourse0
  | 1 => sectionIVRecourse1

private noncomputable def sectionIVWeights : Fin 2 → ℝ
  | 0 => 24 / 25
  | 1 => 1 / 25

private lemma t2_ne_t3 : t2Idx ≠ t3Idx := by decide
private lemma t3_ne_t2 : t3Idx ≠ t2Idx := by decide

private lemma succ_eq_s3_iff (t : Fin 96) : t.succ = s3Idx ↔ t = t2Idx := by
  rw [Fin.ext_iff, Fin.ext_iff]
  dsimp [Fin.succ, s3Idx, t2Idx]
  omega

private lemma castSucc_eq_s3_iff (t : Fin 96) : t.castSucc = s3Idx ↔ t = t3Idx := by
  rw [Fin.ext_iff, Fin.ext_iff]
  dsimp [Fin.castSucc, s3Idx, t3Idx]
  omega

private lemma sectionIVRecourse0_feasible :
    VPPRecourseFeasible sectionIVVPP sectionIVScenario0
      sectionIVDaTrade sectionIVRecourse0 := by
  have hdyn : ∀ t : Fin 96,
      sectionIVRecourse0.soc t.succ = sectionIVRecourse0.soc t.castSucc +
        sectionIVVPP.dt *
          (sectionIVRecourse0.charge t * sectionIVVPP.etaC -
            sectionIVRecourse0.discharge t / sectionIVVPP.etaD) /
          sectionIVVPP.esEnergyCap := fun t ↦ by
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    rw [if_congr (succ_eq_s3_iff t) rfl rfl, if_congr (castSucc_eq_s3_iff t) rfl rfl]
    by_cases h2 : t = t2Idx
    · simp [h2, t2_ne_t3]
      norm_num
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
        norm_num
      · simp [h2, h3]
  have hbal :
      ∑ t : Fin 96,
        (sectionIVRecourse0.charge t * sectionIVVPP.etaC -
          sectionIVRecourse0.discharge t / sectionIVVPP.etaD) *
          sectionIVVPP.dt = 0 := by
    rw [← soc_last_eq_zero_iff_energy_balance sectionIVVPP sectionIVRecourse0 hdyn
      (by dsimp [sectionIVVPP]; norm_num)]
    have hl : Fin.last 96 ≠ s3Idx := by decide
    have h0 : (0 : Fin 97) ≠ s3Idx := by decide
    dsimp only [sectionIVRecourse0]
    simp only [hl, h0, ite_false]
  refine ⟨?_, hdyn, hbal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : Fin 97) ≠ s3Idx := by decide
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    simp only [h0, ite_false]
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    by_cases h2 : t = t2Idx
    · simp [h2, t2_ne_t3]
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
      · simp [h2, h3]
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    by_cases h3 : t = t3Idx
    · simp [h3]
      norm_num
    · simp [h3]
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    split_ifs <;> norm_num
  · intro t
    dsimp only [sectionIVDaTrade, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVDaTrade, sectionIVRecourse0, sectionIVVPP]
    by_cases h2 : t = t2Idx
    · simp [h2]
      norm_num
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
        norm_num
      · simp [h2, h3]
        norm_num
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVScenario0]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVScenario0, sectionIVDaTrade]
    by_cases h2 : t = t2Idx
    · simp [h2, t2_ne_t3]
      norm_num
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
        norm_num
      · simp [h2, h3]
        norm_num
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    by_cases h2 : t = t2Idx
    · simp [h2]
      norm_num
    · simp [h2]
  · intro t
    dsimp only [sectionIVRecourse0, sectionIVVPP]
    by_cases h2 : t = t2Idx
    · simp [h2]
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
        norm_num
      · simp [h2, h3]
        norm_num
  · intro t
    exact ⟨Optimization.isBinary_ite _, Optimization.isBinary_ite _⟩

private lemma sectionIVRecourse1_feasible :
    VPPRecourseFeasible sectionIVVPP sectionIVScenario1
      sectionIVDaTrade sectionIVRecourse1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · dsimp only [sectionIVRecourse1, sectionIVVPP]
    simp
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVDaTrade, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVDaTrade, sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVScenario1]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVScenario1, sectionIVDaTrade]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    dsimp only [sectionIVRecourse1, sectionIVVPP]
    norm_num
  · intro t
    exact ⟨Optimization.isBinary_zero, Optimization.isBinary_one⟩

private lemma sectionIVCost0_eq :
    vppScenarioCost sectionIVVPP sectionIVScenario0
      sectionIVDaTrade sectionIVRecourse0 = 251073 := by
  rw [vppScenarioCost_def]
  have hpt : ∀ t : Fin 96,
      sectionIVScenario0.price t * sectionIVDaTrade t +
          (13 / 10 : ℝ) * sectionIVScenario0.price t * sectionIVRecourse0.balUp t -
          (7 / 10 : ℝ) * sectionIVScenario0.price t * sectionIVRecourse0.balDown t =
        10400 + (if t = t2Idx then (16000 : ℝ) else 0) +
          (if t = t3Idx then (-10108 : ℝ) else 0) := fun t ↦ by
    dsimp only [sectionIVScenario0, sectionIVDaTrade, sectionIVRecourse0]
    by_cases h2 : t = t2Idx
    · simp [h2, t2_ne_t3]
      norm_num
    · by_cases h3 : t = t3Idx
      · simp [h3, t3_ne_t2]
        norm_num
      · simp [h2, h3]
        norm_num
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [sectionIVVPP]
  norm_num

private lemma sectionIVCost1_eq :
    vppScenarioCost sectionIVVPP sectionIVScenario1
      sectionIVDaTrade sectionIVRecourse1 = 1699200 := by
  rw [vppScenarioCost_def]
  have hpt : ∀ t : Fin 96,
      sectionIVScenario1.price t * sectionIVDaTrade t +
          (13 / 10 : ℝ) * sectionIVScenario1.price t * sectionIVRecourse1.balUp t -
          (7 / 10 : ℝ) * sectionIVScenario1.price t * sectionIVRecourse1.balDown t =
        (70800 : ℝ) := fun t ↦ by
    dsimp only [sectionIVScenario1, sectionIVDaTrade, sectionIVRecourse1]
    norm_num
  simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  dsimp only [sectionIVVPP]
  norm_num

/-- Non-vacuity and nontrivial risk-separation witness on the `T = 96` VPP configuration:
`sectionIVVPP` is well-posed, and there exist probability weights `γ`, distinct scenarios
`ξ 0 ≠ ξ 1`, a day-ahead schedule `daTrade`, and feasible recourse schedules `y` exhibiting active
storage charging, active discharging, active upward/downward intraday balancing, and the strict risk
chain `finVaR < recourseObjective < finCVaR` (with `recourseObjective < vppObjective`). -/
theorem sectionIV_feasible_and_cvar_witness :
    IsWellPosedVPP sectionIVVPP ∧
    ∃ (γ : Fin 2 → ℝ) (ξ : Fin 2 → VPPScenario 96) (daTrade : Fin 96 → ℝ)
      (y : Fin 2 → VPPRecourse 96),
      Optimization.IsProbWeights γ ∧
      ξ 0 ≠ ξ 1 ∧
      VPPFeasible sectionIVVPP ξ daTrade y ∧
      (∃ t : Fin 96, 0 < (y 0).charge t) ∧
      (∃ t : Fin 96, 0 < (y 0).discharge t) ∧
      (∃ t : Fin 96, 0 < (y 0).balUp t) ∧
      (∃ t : Fin 96, 0 < (y 0).balDown t) ∧
      (∃ t : Fin 96, 0 < (y 1).balUp t) ∧
      ProbabilityTheory.finVaR γ sectionIVAlpha
          (fun i ↦ vppScenarioCost sectionIVVPP (ξ i) daTrade (y i)) <
        Optimization.recourseObjective γ
          (fun i z ↦ vppScenarioCost sectionIVVPP (ξ i) z (y i)) daTrade ∧
      Optimization.recourseObjective γ
          (fun i z ↦ vppScenarioCost sectionIVVPP (ξ i) z (y i)) daTrade <
        ProbabilityTheory.finCVaR γ sectionIVAlpha
          (fun i ↦ vppScenarioCost sectionIVVPP (ξ i) daTrade (y i)) ∧
      Optimization.recourseObjective γ
          (fun i z ↦ vppScenarioCost sectionIVVPP (ξ i) z (y i)) daTrade <
        vppObjective sectionIVVPP γ ξ sectionIVAlpha sectionIVLambda daTrade y := by
  refine ⟨isWellPosedVPP_sectionIV, sectionIVWeights, sectionIVScenarios, sectionIVDaTrade,
    sectionIVRecourses, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Optimization.isProbWeights_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp [sectionIVWeights] <;> norm_num
    · rw [Fin.sum_univ_two]
      dsimp [sectionIVWeights]
      norm_num
  · intro heq
    have hp := congrArg (fun s : VPPScenario 96 ↦ s.price 0) heq
    dsimp [sectionIVScenarios, sectionIVScenario0, sectionIVScenario1] at hp
    norm_num at hp
  · intro i
    fin_cases i
    · exact sectionIVRecourse0_feasible
    · exact sectionIVRecourse1_feasible
  · exact ⟨t2Idx, by dsimp [sectionIVRecourses, sectionIVRecourse0]; norm_num⟩
  · exact ⟨t3Idx, by dsimp [sectionIVRecourses, sectionIVRecourse0]; norm_num⟩
  · exact ⟨t2Idx, by dsimp [sectionIVRecourses, sectionIVRecourse0]; norm_num⟩
  · refine ⟨t3Idx, ?_⟩
    dsimp only [sectionIVRecourses, sectionIVRecourse0]
    simp only [t3_ne_t2, ite_false, ite_true]
    norm_num
  · exact ⟨0, by dsimp [sectionIVRecourses, sectionIVRecourse1]; norm_num⟩
  all_goals
    let C : Fin 2 → ℝ := fun i ↦
      vppScenarioCost sectionIVVPP (sectionIVScenarios i) sectionIVDaTrade
        (sectionIVRecourses i)
    have hC0 : C 0 = 251073 := sectionIVCost0_eq
    have hC1 : C 1 = 1699200 := sectionIVCost1_eq
    have hγ_dist : ProbabilityTheory.IsProbDist sectionIVWeights := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> dsimp [sectionIVWeights] <;> norm_num
      · rw [Fin.sum_univ_two]
        dsimp [sectionIVWeights]
        norm_num
    have hα_mem : sectionIVAlpha ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [sectionIVAlpha_def]
      constructor <;> norm_num
    have hVaR : ProbabilityTheory.finVaR sectionIVWeights sectionIVAlpha C = 251073 := by
      obtain ⟨i₀, _, hi₀⟩ :=
        ProbabilityTheory.exists_pos_eq_finVaR hγ_dist ⟨hα_mem.1, hα_mem.2.le⟩ C
      fin_cases i₀ <;> dsimp at hi₀
      · rw [← hi₀, hC0]
      · exfalso
        have hlt := ProbabilityTheory.sum_lt_finVaR_lt hγ_dist ⟨hα_mem.1, hα_mem.2.le⟩ C
        rw [← hi₀, Fin.sum_univ_two] at hlt
        have hm0 : (0 : Fin 2) ∈ {i : Fin 2 | C i < C 1} := by
          change C 0 < C 1
          linarith [hC0, hC1]
        have hm1 : (1 : Fin 2) ∉ {i : Fin 2 | C i < C 1} := by
          change ¬ C 1 < C 1
          exact lt_irrefl _
        rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1, sectionIVWeights,
          sectionIVAlpha_def] at hlt
        norm_num at hlt
    have hExp : Optimization.recourseObjective sectionIVWeights
        (fun i z ↦ vppScenarioCost sectionIVVPP (sectionIVScenarios i) z
          (sectionIVRecourses i))
        sectionIVDaTrade = 7724952 / 25 := by
      rw [Optimization.recourseObjective_apply, Fin.sum_univ_two]
      dsimp only [sectionIVScenarios, sectionIVRecourses, sectionIVWeights]
      rw [sectionIVCost0_eq, sectionIVCost1_eq]
      norm_num
    have hCVaR : ProbabilityTheory.finCVaR sectionIVWeights sectionIVAlpha C = 7047873 / 5 := by
      rw [ProbabilityTheory.finCVaR_of_mem_Ioo sectionIVWeights hα_mem C, hVaR, Fin.sum_univ_two]
      change 251073 + (1 - sectionIVAlpha)⁻¹ *
        (sectionIVWeights 0 * max (C 0 - 251073) 0 +
          sectionIVWeights 1 * max (C 1 - 251073) 0) = 7047873 / 5
      rw [hC0, hC1, sectionIVAlpha_def]
      dsimp only [sectionIVWeights]
      norm_num
  · change ProbabilityTheory.finVaR sectionIVWeights sectionIVAlpha C < _
    rw [hVaR, hExp]
    norm_num
  · change _ < ProbabilityTheory.finCVaR sectionIVWeights sectionIVAlpha C
    rw [hExp, hCVaR]
    norm_num
  · rw [vppObjective_eq_expectation_add_finCVaR sectionIVVPP sectionIVWeights
      sectionIVScenarios hα_mem sectionIVLambda sectionIVDaTrade sectionIVRecourses]
    change _ < _ + sectionIVLambda * ProbabilityTheory.finCVaR sectionIVWeights sectionIVAlpha C
    rw [hExp, hCVaR, sectionIVLambda_def]
    norm_num

/-- Counterexample witnessing the printed state-of-charge recurrence discrepancy on the `T = 96`
VPP setup: there exists a physically valid schedule `(ξ, daTrade, y)` satisfying
`VPPRecourseFeasible` (with active charging and discharging, cyclic energy balance, and `y.soc`
remaining in `[0, 1]` and returning to `0.5`) such that every trajectory `soc'` satisfying
`PrintedVPPSoCDynamics` (with the 1-based time index factor `(t.1 + 1 : ℝ)` in place of `p.dt`)
exceeds `socMax = 1` at `t = 3` and fails to return to `socInit = 0.5` at `Fin.last 96`. -/
theorem printedVPPSoCDynamics_discrepancy :
    ∃ (ξ : VPPScenario 96) (daTrade : Fin 96 → ℝ) (y : VPPRecourse 96),
      VPPRecourseFeasible sectionIVVPP ξ daTrade y ∧
      (∃ t : Fin 96, 0 < y.charge t) ∧
      (∃ t : Fin 96, 0 < y.discharge t) ∧
      ∀ soc' : Fin 97 → ℝ, PrintedVPPSoCDynamics sectionIVVPP y soc' →
        (∃ t : Fin 97, sectionIVVPP.socMax < soc' t) ∧
          soc' (Fin.last 96) ≠ sectionIVVPP.socInit := by
  refine ⟨sectionIVScenario0, sectionIVDaTrade, sectionIVRecourse0,
    sectionIVRecourse0_feasible, ⟨t2Idx, by dsimp [sectionIVRecourse0]; norm_num⟩,
    ⟨t3Idx, by dsimp [sectionIVRecourse0]; norm_num⟩, ?_⟩
  intro soc' hprinted
  obtain ⟨hs0, hstep⟩ := (printedVPPSoCDynamics_iff).mp hprinted
  have h1 : soc' ⟨1, by decide⟩ = 1 / 2 := by
    have hs := hstep ⟨0, by decide⟩
    have h01 : (⟨0, by decide⟩ : Fin 96).succ = ⟨1, by decide⟩ := by decide
    have h0c : (⟨0, by decide⟩ : Fin 96).castSucc = 0 := by decide
    have hn2 : (⟨0, by decide⟩ : Fin 96) ≠ t2Idx := by decide
    have hn3 : (⟨0, by decide⟩ : Fin 96) ≠ t3Idx := by decide
    rw [h01, h0c, hs0] at hs
    dsimp only [sectionIVVPP, sectionIVRecourse0] at hs
    simp only [hn2, hn3, ite_false] at hs
    norm_num at hs
    exact hs
  have h2 : soc' ⟨2, by decide⟩ = 1 / 2 := by
    have hs := hstep ⟨1, by decide⟩
    have h11 : (⟨1, by decide⟩ : Fin 96).succ = ⟨2, by decide⟩ := by decide
    have h1c : (⟨1, by decide⟩ : Fin 96).castSucc = ⟨1, by decide⟩ := by decide
    have hn2 : (⟨1, by decide⟩ : Fin 96) ≠ t2Idx := by decide
    have hn3 : (⟨1, by decide⟩ : Fin 96) ≠ t3Idx := by decide
    rw [h11, h1c, h1] at hs
    dsimp only [sectionIVVPP, sectionIVRecourse0] at hs
    simp only [hn2, hn3, ite_false] at hs
    norm_num at hs
    exact hs
  have h3 : soc' ⟨3, by decide⟩ = 77 / 40 := by
    have hs := hstep t2Idx
    have h21 : t2Idx.succ = ⟨3, by decide⟩ := by decide
    have h2c : t2Idx.castSucc = ⟨2, by decide⟩ := by decide
    rw [h21, h2c, h2] at hs
    dsimp only [sectionIVRecourse0, sectionIVVPP] at hs
    simp only [t2_ne_t3, ite_true, ite_false] at hs
    dsimp only [t2Idx] at hs
    norm_num at hs
    exact hs
  have h4 : soc' ⟨4, by decide⟩ = 1 / 40 := by
    have hs := hstep t3Idx
    have h31 : t3Idx.succ = ⟨4, by decide⟩ := by decide
    have h3c : t3Idx.castSucc = ⟨3, by decide⟩ := by decide
    rw [h31, h3c, h3] at hs
    dsimp only [sectionIVRecourse0, sectionIVVPP] at hs
    simp only [t3_ne_t2, ite_false, ite_true] at hs
    dsimp only [t3Idx] at hs
    norm_num at hs
    exact hs
  have htail : ∀ (k : ℕ) (hk : 4 + k ≤ 96),
      soc' ⟨4 + k, by omega⟩ = 1 / 40 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact h4
    | succ m ih =>
      intro hm
      have hs := hstep ⟨4 + m, by omega⟩
      have hsuc : (⟨4 + m, by omega⟩ : Fin 96).succ = ⟨4 + (m + 1), by omega⟩ := by
        ext
        simp [Fin.succ]
        omega
      have hcast : (⟨4 + m, by omega⟩ : Fin 96).castSucc = ⟨4 + m, by omega⟩ := rfl
      have hn2 : (⟨4 + m, by omega⟩ : Fin 96) ≠ t2Idx := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [t2Idx] at hv
        omega
      have hn3 : (⟨4 + m, by omega⟩ : Fin 96) ≠ t3Idx := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [t3Idx] at hv
        omega
      rw [hsuc, hcast, ih (by omega)] at hs
      dsimp only [sectionIVRecourse0, sectionIVVPP] at hs
      simp only [hn2, hn3, ite_false] at hs
      norm_num at hs
      exact hs
  have hlast : soc' (Fin.last 96) = 1 / 40 := by
    have h96 : Fin.last 96 = ⟨4 + 92, by omega⟩ := by decide
    rw [h96]
    exact htail 92 (by omega)
  refine ⟨⟨⟨3, by decide⟩, ?_⟩, ?_⟩
  · rw [h3]
    dsimp [sectionIVVPP]
    norm_num
  · rw [hlast]
    dsimp [sectionIVVPP]
    norm_num

end SectionIVCaseStudy

end Papers.arxiv_2510_15251
