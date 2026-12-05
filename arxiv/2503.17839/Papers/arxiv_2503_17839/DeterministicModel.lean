module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BranchFlow.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic OSP-DER Problem and Radial LinDistFlow Network

Formalization of the deterministic Optimal Sizing and Placement of Distributed Energy Resources
(OSP-DER) problem for photovoltaic (PV) systems and battery energy storage systems (BESS) in radial
distribution networks with lossless linearized branch flow (`LinDistFlow`) constraints, under
standard Lean axioms.

## Main declarations

- **Network, investment, and dispatch carriers**: `DistributionGrid`,
  `DistributionGrid.withLoadsAndPv` (with field-wise `@[simp]` API), `InvestmentPlan`,
  `DispatchSchedule`, `ContinuousDispatch`, and `DispatchSchedule.ofContinuous`.
- **Objectives and feasibility predicates**: `busInvCost`, `totalInvCost`, `slotOpCost`,
  `totalOpCost`, `detObj`, `IsInvestmentFeasible`, `netActiveInj`, `netReactiveInj`,
  `IsContinuousDispatchFeasible`, `IsDispatchFeasible`, `IsDetFeasible`, and `detOptimalValue`.
- **Structural properties and branch-flow bridges**:
  `isDispatchFeasible_iff_continuous_and_binary`, `isDispatchFeasible_to_isLinDistFlowFeasible`,
  `sum_activeGen_eq_sum_load`, `sum_reactiveGen_eq_sum_load`, `ch_mul_ds_eq_zero`,
  `battery_inactive_of_nuBat_eq_zero`, `pv_inactive_of_nuPv_eq_zero`, `soc_eq_init_add_sum`,
  `radialFeeder_flow_and_voltage_unique`, `convex_isContinuousDispatchFeasible_fixed_w`, and
  `twoBus_detFeasible_witness`.

## Source correspondence

Formalizes Section 3.1 (`\label{Det_Model_Subsection}`, Eqs. `(1)`--`(5)`) and the discrete-time
initial/step state-of-charge transitions and bus phase-angle box bounds of Appendix A in
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

Appendix A (`\label{appendix:spARO}`, line 938) omits the investment-coupling term
`-PB(1 - \nu_i^{bt})` present in Section 3.1, Eq. `(5o)`;
`IsContinuousDispatchFeasible` retains Eq. `(5o)`'s coupled bound `ds ≤ PB(1 - w) - PB(1 - nuBat)`.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### 1. Distribution Grid, Investment Plan, and Dispatch Schedule Carriers -/

/-- Distribution network, DER technology parameters, and cost coefficients for the deterministic
OSP-DER planning problem over bus set `B`, directed line set `L`, `T` discrete time slots, and
polyhedral thermal-limit index set `R`. -/
@[ext]
structure DistributionGrid (B L : Type*) (T : ℕ) (R : Type*) where
  /-- Sending bus of each directed distribution line. -/
  fromBus : L → B
  /-- Receiving bus of each directed distribution line. -/
  toBus : L → B
  /-- Resistance of each distribution line. -/
  lineRes : L → ℝ
  /-- Reactance of each distribution line. -/
  lineReact : L → ℝ
  /-- Active-power coefficient in the polyhedral thermal limit for index `r : R`. -/
  thermA : R → ℝ
  /-- Reactive-power coefficient in the polyhedral thermal limit for index `r : R`. -/
  thermB : R → ℝ
  /-- Apparent-power capacity multiplier in the polyhedral thermal limit for index `r : R`. -/
  thermC : R → ℝ
  /-- Maximum apparent power capacity of each distribution line. -/
  lineSmax : L → ℝ
  /-- Active power demand at each bus and time slot. -/
  loadP : B → Fin T → ℝ
  /-- Reactive power demand at each bus and time slot. -/
  loadQ : B → Fin T → ℝ
  /-- Maximum active power output at each bus. -/
  genPmax : B → ℝ
  /-- Minimum reactive power output at each bus. -/
  genQmin : B → ℝ
  /-- Maximum reactive power output at each bus. -/
  genQmax : B → ℝ
  /-- Minimum squared voltage magnitude allowed at each bus. -/
  voltMin : B → ℝ
  /-- Maximum squared voltage magnitude allowed at each bus. -/
  voltMax : B → ℝ
  /-- Minimum voltage phase angle allowed at each bus. -/
  angleMin : B → ℝ
  /-- Maximum voltage phase angle allowed at each bus. -/
  angleMax : B → ℝ
  /-- Normalized available PV generation profile at each time slot. -/
  pvAvail : Fin T → ℝ
  /-- Minimum state-of-charge fraction for BESS units. -/
  socMin : ℝ
  /-- Maximum state-of-charge fraction for BESS units. -/
  socMax : ℝ
  /-- Initial state-of-charge fraction for BESS units. -/
  socInit : ℝ
  /-- BESS charging efficiency. -/
  effCh : ℝ
  /-- BESS discharging efficiency. -/
  effDs : ℝ
  /-- Maximum BESS charging or discharging power. -/
  maxBatPower : ℝ
  /-- Duration of each discrete time slot. -/
  deltaT : ℝ
  /-- Minimum installable capacity for PV or BESS units. -/
  capMin : ℝ
  /-- Maximum installable capacity for PV or BESS units. -/
  capMax : ℝ
  /-- Maximum number of buses where PV systems may be installed. -/
  maxPvCount : ℕ
  /-- Maximum number of buses where BESS units may be installed. -/
  maxBatCount : ℕ
  /-- Marginal capacity investment cost of PV at each bus. -/
  pvMargCost : B → ℝ
  /-- Fixed installation cost of PV at each bus. -/
  pvInstCost : B → ℝ
  /-- Marginal capacity investment cost of BESS at each bus. -/
  batMargCost : B → ℝ
  /-- Fixed installation cost of BESS at each bus. -/
  batInstCost : B → ℝ
  /-- Unit price of active power supplied by the main grid at each bus and time slot. -/
  gridPrice : B → Fin T → ℝ
  /-- Operational cost coefficient for PV active power generation. -/
  pvOpCost : ℝ
  /-- Operational cost coefficient for BESS discharging power. -/
  batOpCost : ℝ

section WithLoadsAndPv
variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Update the active demand profile `loadP` and normalized PV availability `pvAvail` of a
`DistributionGrid` while keeping all other network, DER, and cost parameters unchanged. -/
def DistributionGrid.withLoadsAndPv (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : DistributionGrid B L T R :=
  { G with loadP := pl, pvAvail := pv }

theorem DistributionGrid.withLoadsAndPv_def (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    G.withLoadsAndPv pl pv = { G with loadP := pl, pvAvail := pv } := rfl

@[simp] theorem DistributionGrid.withLoadsAndPv_fromBus (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).fromBus = G.fromBus := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_toBus (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).toBus = G.toBus := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_lineRes (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).lineRes = G.lineRes := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_lineReact (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).lineReact = G.lineReact := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_thermA (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).thermA = G.thermA := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_thermB (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).thermB = G.thermB := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_thermC (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).thermC = G.thermC := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_lineSmax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).lineSmax = G.lineSmax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_loadP (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).loadP = pl := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_loadQ (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).loadQ = G.loadQ := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_genPmax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).genPmax = G.genPmax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_genQmin (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).genQmin = G.genQmin := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_genQmax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).genQmax = G.genQmax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_voltMin (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).voltMin = G.voltMin := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_voltMax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).voltMax = G.voltMax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_angleMin (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).angleMin = G.angleMin := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_angleMax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).angleMax = G.angleMax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_pvAvail (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).pvAvail = pv := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_socMin (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).socMin = G.socMin := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_socMax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).socMax = G.socMax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_socInit (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).socInit = G.socInit := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_effCh (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).effCh = G.effCh := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_effDs (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).effDs = G.effDs := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_maxBatPower (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).maxBatPower = G.maxBatPower := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_deltaT (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).deltaT = G.deltaT := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_capMin (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).capMin = G.capMin := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_capMax (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).capMax = G.capMax := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_maxPvCount (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).maxPvCount = G.maxPvCount := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_maxBatCount (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).maxBatCount = G.maxBatCount := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_pvMargCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).pvMargCost = G.pvMargCost := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_pvInstCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).pvInstCost = G.pvInstCost := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_batMargCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).batMargCost = G.batMargCost := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_batInstCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).batInstCost = G.batInstCost := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_gridPrice (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).gridPrice = G.gridPrice := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_pvOpCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) : (G.withLoadsAndPv pl pv).pvOpCost = G.pvOpCost := rfl
@[simp] theorem DistributionGrid.withLoadsAndPv_batOpCost (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) :
    (G.withLoadsAndPv pl pv).batOpCost = G.batOpCost := rfl

end WithLoadsAndPv

/-- First-stage DER placement indicators (`nuPv`, `nuBat`) and installed capacities (`gammaPv`,
`gammaBat`) across buses `B`. -/
@[ext]
structure InvestmentPlan (B : Type*) where
  /-- PV installation binary indicator at each bus. -/
  nuPv : B → ℝ
  /-- BESS installation binary indicator at each bus. -/
  nuBat : B → ℝ
  /-- Installed PV capacity at each bus. -/
  gammaPv : B → ℝ
  /-- Installed BESS capacity at each bus. -/
  gammaBat : B → ℝ

/-- Second-stage operational dispatch variables across buses `B`, directed lines `L`, and
discrete time slots `Fin T`. -/
@[ext]
structure DispatchSchedule (B L : Type*) (T : ℕ) where
  /-- Active power supplied by the main grid at each bus and time slot. -/
  pg : B → Fin T → ℝ
  /-- Active power generated by PV at each bus and time slot. -/
  pv : B → Fin T → ℝ
  /-- BESS charging active power at each bus and time slot. -/
  ch : B → Fin T → ℝ
  /-- BESS discharging active power at each bus and time slot. -/
  ds : B → Fin T → ℝ
  /-- BESS state of charge at each bus and time slot. -/
  soc : B → Fin T → ℝ
  /-- Squared voltage magnitude at each bus and time slot. -/
  v : B → Fin T → ℝ
  /-- Voltage phase angle at each bus and time slot. -/
  angle : B → Fin T → ℝ
  /-- BESS charging mode indicator (`1` if charging, `0` otherwise). -/
  w : B → Fin T → ℝ
  /-- Reactive power supplied by the main grid at each bus and time slot. -/
  qg : B → Fin T → ℝ
  /-- Active power flow along each directed line and time slot. -/
  lineP : L → Fin T → ℝ
  /-- Reactive power flow along each directed line and time slot. -/
  lineQ : L → Fin T → ℝ

/-- Tuple of the ten continuous operational dispatch variables `(pg, pv, ch, ds, soc, v, angle,
qg, lineP, lineQ)` for fixed charging-mode indicators `w`. -/
abbrev ContinuousDispatch (B L : Type*) (T : ℕ) :=
  (B → Fin T → ℝ) × (B → Fin T → ℝ) × (B → Fin T → ℝ) × (B → Fin T → ℝ) ×
  (B → Fin T → ℝ) × (B → Fin T → ℝ) × (B → Fin T → ℝ) × (B → Fin T → ℝ) ×
  (L → Fin T → ℝ) × (L → Fin T → ℝ)

/-- Assemble a `DispatchSchedule` from fixed charging-mode indicators `w` and a
`ContinuousDispatch`. -/
def DispatchSchedule.ofContinuous {B L : Type*} {T : ℕ} (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : DispatchSchedule B L T where
  pg := z.1
  pv := z.2.1
  ch := z.2.2.1
  ds := z.2.2.2.1
  soc := z.2.2.2.2.1
  v := z.2.2.2.2.2.1
  angle := z.2.2.2.2.2.2.1
  w := w
  qg := z.2.2.2.2.2.2.2.1
  lineP := z.2.2.2.2.2.2.2.2.1
  lineQ := z.2.2.2.2.2.2.2.2.2

theorem DispatchSchedule.ofContinuous_def {B L : Type*} {T : ℕ} (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) :
    DispatchSchedule.ofContinuous w z =
      ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, w,
        z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2⟩ := rfl

@[simp, grind =] theorem DispatchSchedule.ofContinuous_pg {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).pg = z.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_pv {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).pv = z.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_ch {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).ch = z.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_ds {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).ds = z.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_soc {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).soc = z.2.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_v {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).v = z.2.2.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_angle {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).angle = z.2.2.2.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_w {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).w = w := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_qg {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).qg = z.2.2.2.2.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_lineP {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).lineP = z.2.2.2.2.2.2.2.2.1 := rfl
@[simp, grind =] theorem DispatchSchedule.ofContinuous_lineQ {B L : Type*} {T : ℕ}
    (w : B → Fin T → ℝ) (z : ContinuousDispatch B L T) :
    (DispatchSchedule.ofContinuous w z).lineQ = z.2.2.2.2.2.2.2.2.2 := rfl

/-! ### 2. Objectives and Deterministic OSP-DER Constraints -/

section ModelDefinitions
variable {B L : Type*} {T : ℕ} {R : Type*}

/-- DER investment cost at bus `i` combining marginal capacity and fixed installation costs for
PV and BESS. -/
def busInvCost (G : DistributionGrid B L T R) (x : InvestmentPlan B) (i : B) : ℝ :=
  x.gammaPv i * G.pvMargCost i + x.nuPv i * G.pvInstCost i +
    x.gammaBat i * G.batMargCost i + x.nuBat i * G.batInstCost i

theorem busInvCost_def (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    busInvCost G x = fun i ↦ x.gammaPv i * G.pvMargCost i + x.nuPv i * G.pvInstCost i +
      x.gammaBat i * G.batMargCost i + x.nuBat i * G.batInstCost i := rfl

@[simp, grind =]
theorem busInvCost_apply (G : DistributionGrid B L T R) (x : InvestmentPlan B) (i : B) :
    busInvCost G x i = x.gammaPv i * G.pvMargCost i + x.nuPv i * G.pvInstCost i +
      x.gammaBat i * G.batMargCost i + x.nuBat i * G.batInstCost i := rfl

/-- Total DER investment cost summed across all network buses. -/
def totalInvCost [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B) : ℝ :=
  ∑ i : B, busInvCost G x i

theorem totalInvCost_def [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    totalInvCost G x = ∑ i : B, busInvCost G x i := rfl

@[simp, grind =]
theorem totalInvCost_eq [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    totalInvCost G x = ∑ i : B, busInvCost G x i := rfl

/-- Operational cost at bus `i` and time slot `t` across grid imports, PV generation, and BESS
discharging. -/
def slotOpCost (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) : ℝ :=
  G.gridPrice i t * y.pg i t + G.pvOpCost * y.pv i t + G.batOpCost * y.ds i t

theorem slotOpCost_def (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) :
    slotOpCost G y = fun i t ↦
      G.gridPrice i t * y.pg i t + G.pvOpCost * y.pv i t + G.batOpCost * y.ds i t := rfl

@[simp, grind =]
theorem slotOpCost_apply (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) :
    slotOpCost G y i t =
      G.gridPrice i t * y.pg i t + G.pvOpCost * y.pv i t + G.batOpCost * y.ds i t := rfl

/-- Total operational cost summed over all buses and time slots. -/
def totalOpCost [Fintype B] (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) : ℝ :=
  ∑ i : B, ∑ t : Fin T, slotOpCost G y i t

theorem totalOpCost_def [Fintype B] (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) :
    totalOpCost G y = ∑ i : B, ∑ t : Fin T, slotOpCost G y i t := rfl

@[simp, grind =]
theorem totalOpCost_eq [Fintype B] (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) :
    totalOpCost G y = ∑ i : B, ∑ t : Fin T, slotOpCost G y i t := rfl

/-- Total deterministic OSP-DER objective combining investment and operational costs. -/
def detObj [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) : ℝ :=
  totalInvCost G x + totalOpCost G y

theorem detObj_def [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    detObj G x y = totalInvCost G x + totalOpCost G y := rfl

@[simp, grind =]
theorem detObj_eq [Fintype B] (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    detObj G x y = totalInvCost G x + totalOpCost G y := rfl

/-- First-stage DER investment feasibility predicate: binary placement indicators `nuPv, nuBat`,
capacity linking bounds `capMin * nu ≤ gamma ≤ capMax * nu`, and system-wide installation count
budgets `maxPvCount` and `maxBatCount`. -/
def IsInvestmentFeasible [Fintype B] (G : DistributionGrid B L T R)
    (x : InvestmentPlan B) : Prop :=
  (∀ i : B, Optimization.IsBinary (x.nuPv i)) ∧
  (∀ i : B, Optimization.IsBinary (x.nuBat i)) ∧
  (∀ i : B, G.capMin * x.nuPv i ≤ x.gammaPv i ∧ x.gammaPv i ≤ G.capMax * x.nuPv i) ∧
  (∑ i : B, x.nuPv i ≤ (G.maxPvCount : ℝ)) ∧
  (∀ i : B, G.capMin * x.nuBat i ≤ x.gammaBat i ∧ x.gammaBat i ≤ G.capMax * x.nuBat i) ∧
  (∑ i : B, x.nuBat i ≤ (G.maxBatCount : ℝ))

theorem isInvestmentFeasible_def [Fintype B] (G : DistributionGrid B L T R)
    (x : InvestmentPlan B) :
    IsInvestmentFeasible G x =
      ((∀ i : B, Optimization.IsBinary (x.nuPv i)) ∧
      (∀ i : B, Optimization.IsBinary (x.nuBat i)) ∧
      (∀ i : B, G.capMin * x.nuPv i ≤ x.gammaPv i ∧ x.gammaPv i ≤ G.capMax * x.nuPv i) ∧
      (∑ i : B, x.nuPv i ≤ (G.maxPvCount : ℝ)) ∧
      (∀ i : B, G.capMin * x.nuBat i ≤ x.gammaBat i ∧ x.gammaBat i ≤ G.capMax * x.nuBat i) ∧
      (∑ i : B, x.nuBat i ≤ (G.maxBatCount : ℝ))) := rfl

@[simp, grind =]
theorem isInvestmentFeasible_iff [Fintype B] (G : DistributionGrid B L T R)
    (x : InvestmentPlan B) :
    IsInvestmentFeasible G x ↔
      (∀ i : B, Optimization.IsBinary (x.nuPv i)) ∧
      (∀ i : B, Optimization.IsBinary (x.nuBat i)) ∧
      (∀ i : B, G.capMin * x.nuPv i ≤ x.gammaPv i ∧ x.gammaPv i ≤ G.capMax * x.nuPv i) ∧
      (∑ i : B, x.nuPv i ≤ (G.maxPvCount : ℝ)) ∧
      (∀ i : B, G.capMin * x.nuBat i ≤ x.gammaBat i ∧ x.gammaBat i ≤ G.capMax * x.nuBat i) ∧
      (∑ i : B, x.nuBat i ≤ (G.maxBatCount : ℝ)) := Iff.rfl

/-- Net active power injection `pg + pv - loadP + ds - ch` at bus `i` and time slot `t`. -/
def netActiveInj (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) : ℝ :=
  y.pg i t + y.pv i t - G.loadP i t + y.ds i t - y.ch i t

theorem netActiveInj_def (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) :
    netActiveInj G y = fun i t ↦
      y.pg i t + y.pv i t - G.loadP i t + y.ds i t - y.ch i t := rfl

@[simp, grind =]
theorem netActiveInj_apply (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) :
    netActiveInj G y i t = y.pg i t + y.pv i t - G.loadP i t + y.ds i t - y.ch i t := rfl

/-- Net reactive power injection `qg - loadQ` at bus `i` and time slot `t`. -/
def netReactiveInj (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) : ℝ :=
  y.qg i t - G.loadQ i t

theorem netReactiveInj_def (G : DistributionGrid B L T R) (y : DispatchSchedule B L T) :
    netReactiveInj G y = fun i t ↦ y.qg i t - G.loadQ i t := rfl

@[simp, grind =]
theorem netReactiveInj_apply (G : DistributionGrid B L T R) (y : DispatchSchedule B L T)
    (i : B) (t : Fin T) :
    netReactiveInj G y i t = y.qg i t - G.loadQ i t := rfl

/-- Continuous-relaxation operational feasibility predicate for a second-stage schedule `y` given
first-stage investment `x`, enforcing nodal active/reactive LinDistFlow balance, generation and
voltage box bounds, Ohm voltage drops, polyhedral thermal limits, phase-angle differences and box
bounds, PV availability caps, discrete-time BESS state-of-charge dynamics and bounds,
charging/discharging power limits, indicator linking `w ≤ nuBat`, nonnegativity, and `0 ≤ w ≤ 1`. -/
def IsContinuousDispatchFeasible [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) : Prop :=
  (∀ (i : B) (t : Fin T),
    (∑ l : L with G.fromBus l = i, y.lineP l t) -
      (∑ l : L with G.toBus l = i, y.lineP l t) = netActiveInj G y i t) ∧
  (∀ (i : B) (t : Fin T),
    (∑ l : L with G.fromBus l = i, y.lineQ l t) -
      (∑ l : L with G.toBus l = i, y.lineQ l t) = netReactiveInj G y i t) ∧
  (∀ (i : B) (t : Fin T), y.pg i t ≤ G.genPmax i) ∧
  (∀ (i : B) (t : Fin T), G.genQmin i ≤ y.qg i t ∧ y.qg i t ≤ G.genQmax i) ∧
  (∀ (i : B) (t : Fin T), G.voltMin i ≤ y.v i t ∧ y.v i t ≤ G.voltMax i) ∧
  (∀ (l : L) (t : Fin T),
    y.v (G.toBus l) t = y.v (G.fromBus l) t -
      2 * (G.lineRes l * y.lineP l t + G.lineReact l * y.lineQ l t)) ∧
  (∀ (l : L) (t : Fin T) (r : R),
    y.lineP l t * G.thermA r + y.lineQ l t * G.thermB r +
      G.lineSmax l * G.thermC r ≤ 0) ∧
  (∀ (l : L) (t : Fin T),
    y.angle (G.fromBus l) t - y.angle (G.toBus l) t =
      G.lineReact l * y.lineP l t - G.lineRes l * y.lineQ l t) ∧
  (∀ (i : B) (t : Fin T), G.angleMin i ≤ y.angle i t ∧ y.angle i t ≤ G.angleMax i) ∧
  (∀ (i : B) (t : Fin T), y.pv i t ≤ G.pvAvail t * x.gammaPv i) ∧
  (∀ (i : B) (ht : 0 < T),
    y.soc i ⟨0, ht⟩ = G.socInit * x.gammaBat i +
      (G.effCh * y.ch i ⟨0, ht⟩ - y.ds i ⟨0, ht⟩ / G.effDs) * G.deltaT) ∧
  (∀ (i : B) (t : ℕ) (ht : t + 1 < T),
    y.soc i ⟨t + 1, ht⟩ = y.soc i ⟨t, Nat.lt_of_succ_lt ht⟩ +
      (G.effCh * y.ch i ⟨t + 1, ht⟩ - y.ds i ⟨t + 1, ht⟩ / G.effDs) * G.deltaT) ∧
  (∀ (i : B) (t : Fin T),
    G.socMin * x.gammaBat i ≤ y.soc i t ∧ y.soc i t ≤ G.socMax * x.gammaBat i) ∧
  (∀ (i : B) (t : Fin T), y.ch i t ≤ G.maxBatPower * y.w i t) ∧
  (∀ (i : B) (t : Fin T),
    y.ds i t ≤ G.maxBatPower * (1 - y.w i t) - G.maxBatPower * (1 - x.nuBat i)) ∧
  (∀ (i : B) (t : Fin T), y.w i t ≤ x.nuBat i) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.pg i t) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.pv i t) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.ch i t) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.ds i t) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.soc i t) ∧
  (∀ (i : B) (t : Fin T), 0 ≤ y.w i t ∧ y.w i t ≤ 1)

theorem isContinuousDispatchFeasible_def [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsContinuousDispatchFeasible G x y =
      ((∀ (i : B) (t : Fin T),
        (∑ l : L with G.fromBus l = i, y.lineP l t) -
          (∑ l : L with G.toBus l = i, y.lineP l t) = netActiveInj G y i t) ∧
      (∀ (i : B) (t : Fin T),
        (∑ l : L with G.fromBus l = i, y.lineQ l t) -
          (∑ l : L with G.toBus l = i, y.lineQ l t) = netReactiveInj G y i t) ∧
      (∀ (i : B) (t : Fin T), y.pg i t ≤ G.genPmax i) ∧
      (∀ (i : B) (t : Fin T), G.genQmin i ≤ y.qg i t ∧ y.qg i t ≤ G.genQmax i) ∧
      (∀ (i : B) (t : Fin T), G.voltMin i ≤ y.v i t ∧ y.v i t ≤ G.voltMax i) ∧
      (∀ (l : L) (t : Fin T),
        y.v (G.toBus l) t = y.v (G.fromBus l) t -
          2 * (G.lineRes l * y.lineP l t + G.lineReact l * y.lineQ l t)) ∧
      (∀ (l : L) (t : Fin T) (r : R),
        y.lineP l t * G.thermA r + y.lineQ l t * G.thermB r +
          G.lineSmax l * G.thermC r ≤ 0) ∧
      (∀ (l : L) (t : Fin T),
        y.angle (G.fromBus l) t - y.angle (G.toBus l) t =
          G.lineReact l * y.lineP l t - G.lineRes l * y.lineQ l t) ∧
      (∀ (i : B) (t : Fin T), G.angleMin i ≤ y.angle i t ∧ y.angle i t ≤ G.angleMax i) ∧
      (∀ (i : B) (t : Fin T), y.pv i t ≤ G.pvAvail t * x.gammaPv i) ∧
      (∀ (i : B) (ht : 0 < T),
        y.soc i ⟨0, ht⟩ = G.socInit * x.gammaBat i +
          (G.effCh * y.ch i ⟨0, ht⟩ - y.ds i ⟨0, ht⟩ / G.effDs) * G.deltaT) ∧
      (∀ (i : B) (t : ℕ) (ht : t + 1 < T),
        y.soc i ⟨t + 1, ht⟩ = y.soc i ⟨t, Nat.lt_of_succ_lt ht⟩ +
          (G.effCh * y.ch i ⟨t + 1, ht⟩ - y.ds i ⟨t + 1, ht⟩ / G.effDs) * G.deltaT) ∧
      (∀ (i : B) (t : Fin T),
        G.socMin * x.gammaBat i ≤ y.soc i t ∧ y.soc i t ≤ G.socMax * x.gammaBat i) ∧
      (∀ (i : B) (t : Fin T), y.ch i t ≤ G.maxBatPower * y.w i t) ∧
      (∀ (i : B) (t : Fin T),
        y.ds i t ≤ G.maxBatPower * (1 - y.w i t) - G.maxBatPower * (1 - x.nuBat i)) ∧
      (∀ (i : B) (t : Fin T), y.w i t ≤ x.nuBat i) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.pg i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.pv i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.ch i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.ds i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.soc i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.w i t ∧ y.w i t ≤ 1)) := rfl

@[simp, grind =]
theorem isContinuousDispatchFeasible_iff [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsContinuousDispatchFeasible G x y ↔
      (∀ (i : B) (t : Fin T),
        (∑ l : L with G.fromBus l = i, y.lineP l t) -
          (∑ l : L with G.toBus l = i, y.lineP l t) = netActiveInj G y i t) ∧
      (∀ (i : B) (t : Fin T),
        (∑ l : L with G.fromBus l = i, y.lineQ l t) -
          (∑ l : L with G.toBus l = i, y.lineQ l t) = netReactiveInj G y i t) ∧
      (∀ (i : B) (t : Fin T), y.pg i t ≤ G.genPmax i) ∧
      (∀ (i : B) (t : Fin T), G.genQmin i ≤ y.qg i t ∧ y.qg i t ≤ G.genQmax i) ∧
      (∀ (i : B) (t : Fin T), G.voltMin i ≤ y.v i t ∧ y.v i t ≤ G.voltMax i) ∧
      (∀ (l : L) (t : Fin T),
        y.v (G.toBus l) t = y.v (G.fromBus l) t -
          2 * (G.lineRes l * y.lineP l t + G.lineReact l * y.lineQ l t)) ∧
      (∀ (l : L) (t : Fin T) (r : R),
        y.lineP l t * G.thermA r + y.lineQ l t * G.thermB r +
          G.lineSmax l * G.thermC r ≤ 0) ∧
      (∀ (l : L) (t : Fin T),
        y.angle (G.fromBus l) t - y.angle (G.toBus l) t =
          G.lineReact l * y.lineP l t - G.lineRes l * y.lineQ l t) ∧
      (∀ (i : B) (t : Fin T), G.angleMin i ≤ y.angle i t ∧ y.angle i t ≤ G.angleMax i) ∧
      (∀ (i : B) (t : Fin T), y.pv i t ≤ G.pvAvail t * x.gammaPv i) ∧
      (∀ (i : B) (ht : 0 < T),
        y.soc i ⟨0, ht⟩ = G.socInit * x.gammaBat i +
          (G.effCh * y.ch i ⟨0, ht⟩ - y.ds i ⟨0, ht⟩ / G.effDs) * G.deltaT) ∧
      (∀ (i : B) (t : ℕ) (ht : t + 1 < T),
        y.soc i ⟨t + 1, ht⟩ = y.soc i ⟨t, Nat.lt_of_succ_lt ht⟩ +
          (G.effCh * y.ch i ⟨t + 1, ht⟩ - y.ds i ⟨t + 1, ht⟩ / G.effDs) * G.deltaT) ∧
      (∀ (i : B) (t : Fin T),
        G.socMin * x.gammaBat i ≤ y.soc i t ∧ y.soc i t ≤ G.socMax * x.gammaBat i) ∧
      (∀ (i : B) (t : Fin T), y.ch i t ≤ G.maxBatPower * y.w i t) ∧
      (∀ (i : B) (t : Fin T),
        y.ds i t ≤ G.maxBatPower * (1 - y.w i t) - G.maxBatPower * (1 - x.nuBat i)) ∧
      (∀ (i : B) (t : Fin T), y.w i t ≤ x.nuBat i) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.pg i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.pv i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.ch i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.ds i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.soc i t) ∧
      (∀ (i : B) (t : Fin T), 0 ≤ y.w i t ∧ y.w i t ≤ 1) := Iff.rfl

/-- Full MILP operational feasibility for a second-stage schedule `y` given investment `x`:
continuous dispatch feasibility together with binary charging-mode indicators `y.w i t`. -/
def IsDispatchFeasible [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) : Prop :=
  IsContinuousDispatchFeasible G x y ∧ ∀ (i : B) (t : Fin T), Optimization.IsBinary (y.w i t)

theorem isDispatchFeasible_def [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsDispatchFeasible G x y =
      (IsContinuousDispatchFeasible G x y ∧
        ∀ (i : B) (t : Fin T), Optimization.IsBinary (y.w i t)) := rfl

@[simp, grind =]
theorem isDispatchFeasible_iff [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsDispatchFeasible G x y ↔
      IsContinuousDispatchFeasible G x y ∧
        ∀ (i : B) (t : Fin T), Optimization.IsBinary (y.w i t) := Iff.rfl

/-- Joint feasibility of an investment-dispatch pair `(x, y)` for the deterministic OSP-DER
problem. -/
def IsDetFeasible [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) : Prop :=
  IsInvestmentFeasible G x ∧ IsDispatchFeasible G x y

theorem isDetFeasible_def [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsDetFeasible G x y = (IsInvestmentFeasible G x ∧ IsDispatchFeasible G x y) := rfl

@[simp, grind =]
theorem isDetFeasible_iff [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (y : DispatchSchedule B L T) :
    IsDetFeasible G x y ↔ IsInvestmentFeasible G x ∧ IsDispatchFeasible G x y := Iff.rfl

/-- Optimal objective value of the deterministic OSP-DER problem, defined as the infimum of
`detObj G x y` over all feasible investment-dispatch pairs `(x, y)`. -/
noncomputable def detOptimalValue [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) : ℝ :=
  sInf { z : ℝ | ∃ (x : InvestmentPlan B) (y : DispatchSchedule B L T),
    IsDetFeasible G x y ∧ detObj G x y = z }

theorem detOptimalValue_def [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) :
    detOptimalValue G = sInf { z : ℝ | ∃ (x : InvestmentPlan B) (y : DispatchSchedule B L T),
      IsDetFeasible G x y ∧ detObj G x y = z } := rfl

end ModelDefinitions

/-! ### 3. Structural Properties and LinDistFlow Bridges -/

section Theorems
variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Characterization of full MILP dispatch feasibility as continuous dispatch feasibility plus
binary charging indicators `y.w i t`. -/
theorem isDispatchFeasible_iff_continuous_and_binary [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    IsDispatchFeasible G x y ↔
      IsContinuousDispatchFeasible G x y ∧ ∀ i t, Optimization.IsBinary (y.w i t) :=
  Iff.rfl

private lemma directedIncidenceMatrix_mulVec_eq_neg_sub [Fintype L] [DecidableEq B]
    (fromBus toBus : L → B) (f : L → ℝ) (i : B) :
    Matrix.mulVec (ElectricalNetwork.directedIncidenceMatrix fromBus toBus) f i =
      -((∑ l : L with fromBus l = i, f l) - (∑ l : L with toBus l = i, f l)) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [ElectricalNetwork.directedIncidenceMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_filter, Finset.sum_sub_distrib, @eq_comm B i]
  ring

/-- Continuous dispatch feasibility at period `t` induces a lossless
`Optimization.IsLinDistFlowFeasible` state for any slack bus `i₀` and apparent-power capacity
profile `sMax` bounding `(y.lineP · t, y.lineQ · t)`. -/
theorem IsContinuousDispatchFeasible.to_isLinDistFlowFeasible_of_thermal [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (hvmin : ∀ i : B, 0 ≤ G.voltMin i)
    (t : Fin T) (sMax : L → ℝ)
    (hth : Optimization.IsBranchThermalBounded sMax
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t))
    (i₀ : B) :
    Optimization.IsLinDistFlowFeasible G.fromBus G.toBus i₀ (y.v i₀ t)
      G.lineRes G.lineReact sMax G.voltMin G.voltMax
      (fun i ↦ netActiveInj G y i t) (fun i ↦ netReactiveInj G y i t)
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t) (fun i ↦ y.v i t) := by
  rcases hy with ⟨hpbal, hqbal, -, -, hvlim, hohm, -⟩
  rw [Optimization.isLinDistFlowFeasible_iff]
  refine ⟨rfl, fun i _ ↦ ?_, fun i _ ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun i ↦ hvlim i t, hth⟩
  · rw [directedIncidenceMatrix_mulVec_eq_neg_sub, hpbal i t]
  · rw [directedIncidenceMatrix_mulVec_eq_neg_sub, hqbal i t]
  · simp only [Pi.zero_apply, mul_zero, add_zero]
    exact hohm l t
  · exact (hvmin i).trans (hvlim i t).1

/-- Continuous dispatch feasibility at period `t` induces a lossless
`Optimization.IsLinDistFlowFeasible` state for any choice of slack bus `i₀`, provided voltage
lower bounds are nonnegative and the branch flows satisfy the quadratic thermal bound `G.lineSmax`.
-/
theorem IsContinuousDispatchFeasible.to_isLinDistFlowFeasible [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (hvmin : ∀ i : B, 0 ≤ G.voltMin i)
    (t : Fin T)
    (hth : Optimization.IsBranchThermalBounded G.lineSmax
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t))
    (i₀ : B) :
    Optimization.IsLinDistFlowFeasible G.fromBus G.toBus i₀ (y.v i₀ t)
      G.lineRes G.lineReact G.lineSmax G.voltMin G.voltMax
      (fun i ↦ netActiveInj G y i t) (fun i ↦ netReactiveInj G y i t)
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t) (fun i ↦ y.v i t) :=
  hy.to_isLinDistFlowFeasible_of_thermal hvmin t G.lineSmax hth i₀

/-- Every MILP-feasible dispatch schedule induces a lossless `Optimization.IsLinDistFlowFeasible`
state at each period `t` for any slack bus `i₀`, given nonnegative voltage lower bounds and
quadratic branch thermal bounds. -/
theorem isDispatchFeasible_to_isLinDistFlowFeasible [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsDispatchFeasible G x y) (hvmin : ∀ i : B, 0 ≤ G.voltMin i)
    (t : Fin T)
    (hth : Optimization.IsBranchThermalBounded G.lineSmax
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t))
    (i₀ : B) :
    Optimization.IsLinDistFlowFeasible G.fromBus G.toBus i₀ (y.v i₀ t)
      G.lineRes G.lineReact G.lineSmax G.voltMin G.voltMax
      (fun i ↦ netActiveInj G y i t) (fun i ↦ netReactiveInj G y i t)
      (fun l ↦ y.lineP l t) (fun l ↦ y.lineQ l t) (fun i ↦ y.v i t) :=
  hy.1.to_isLinDistFlowFeasible hvmin t hth i₀

/-- System-wide active power conservation at period `t`: summing net active generation
`pg + pv + ds - ch` across all buses equals total active load `∑ i, G.loadP i t`, derived via
`Optimization.sum_nodalNetBranchFlow`. -/
theorem sum_activeGen_eq_sum_load [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (t : Fin T) :
    ∑ i : B, (y.pg i t + y.pv i t + y.ds i t - y.ch i t) = ∑ i : B, G.loadP i t := by
  have hsum := Optimization.sum_nodalNetBranchFlow G.fromBus G.toBus G.lineRes
    (fun l ↦ y.lineP l t) 0
  have hterm : ∀ i : B,
      Optimization.nodalNetBranchFlow G.fromBus G.toBus G.lineRes (fun l ↦ y.lineP l t) 0 i =
        -netActiveInj G y i t := fun i ↦ by
    rw [Optimization.nodalNetBranchFlow_zero_loss_apply,
      directedIncidenceMatrix_mulVec_eq_neg_sub, hy.1 i t]
  simp only [hterm, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero,
    Finset.sum_neg_distrib, neg_eq_zero] at hsum
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [netActiveInj_apply]
  ring

/-- System-wide reactive power conservation at period `t`: summing reactive generation `qg` across
all buses equals total reactive load `∑ i, G.loadQ i t`, derived via
`Optimization.sum_nodalNetBranchFlow`. -/
theorem sum_reactiveGen_eq_sum_load [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (t : Fin T) :
    ∑ i : B, y.qg i t = ∑ i : B, G.loadQ i t := by
  have hsum := Optimization.sum_nodalNetBranchFlow G.fromBus G.toBus G.lineReact
    (fun l ↦ y.lineQ l t) 0
  have hterm : ∀ i : B,
      Optimization.nodalNetBranchFlow G.fromBus G.toBus G.lineReact (fun l ↦ y.lineQ l t) 0 i =
        -netReactiveInj G y i t := fun i ↦ by
    rw [Optimization.nodalNetBranchFlow_zero_loss_apply,
      directedIncidenceMatrix_mulVec_eq_neg_sub, hy.2.1 i t]
  simp only [hterm, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero,
    Finset.sum_neg_distrib, neg_eq_zero] at hsum
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [netReactiveInj_apply] using hsum

/-- Complementarity of BESS charging and discharging (`ch * ds = 0`): when `0 ≤ G.maxBatPower` and
`x.nuBat i ≤ 1` (in particular under `IsInvestmentFeasible`), binary `y.w i t` prevents
simultaneous charging and discharging. -/
theorem ch_mul_ds_eq_zero [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hx : IsInvestmentFeasible G x) (hy : IsDispatchFeasible G x y)
    (hPB : 0 ≤ G.maxBatPower) (i : B) (t : Fin T) :
    y.ch i t * y.ds i t = 0 := by
  rcases hy.1 with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, hds, -, -, -, hch0, hds0, -⟩
  rcases hy.2 i t with hw0 | hw1
  · have hch_le : y.ch i t ≤ 0 := by
      have h := hch i t
      rwa [hw0, mul_zero] at h
    have hch_eq : y.ch i t = 0 := le_antisymm hch_le (hch0 i t)
    rw [hch_eq, zero_mul]
  · have hnu_le : x.nuBat i ≤ 1 := (hx.2.1 i).le_one
    have hds_le : y.ds i t ≤ 0 := by
      have h := hds i t
      rw [hw1, sub_self, mul_zero, zero_sub] at h
      have hnonneg : 0 ≤ G.maxBatPower * (1 - x.nuBat i) :=
        mul_nonneg hPB (sub_nonneg.mpr hnu_le)
      linarith
    have hds_eq : y.ds i t = 0 := le_antisymm hds_le (hds0 i t)
    rw [hds_eq, mul_zero]

/-- If no BESS is installed at bus `i` (`x.nuBat i = 0`), then the charging indicator, charging
power, and discharging power all vanish at bus `i` across all periods. -/
theorem battery_inactive_of_nuBat_eq_zero [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) {i : B} (hnu : x.nuBat i = 0)
    (t : Fin T) :
    y.w i t = 0 ∧ y.ch i t = 0 ∧ y.ds i t = 0 := by
  rcases hy with
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, hds, hw, -, -, hch0, hds0, -, hw01⟩
  have hw_le : y.w i t ≤ 0 := by
    have h := hw i t
    rwa [hnu] at h
  have hw_eq : y.w i t = 0 := le_antisymm hw_le (hw01 i t).1
  have hch_le : y.ch i t ≤ 0 := by
    have h := hch i t
    rwa [hw_eq, mul_zero] at h
  have hch_eq : y.ch i t = 0 := le_antisymm hch_le (hch0 i t)
  have hds_le : y.ds i t ≤ 0 := by
    have h := hds i t
    rw [hw_eq, hnu, sub_zero, mul_one, sub_self] at h
    exact h
  exact ⟨hw_eq, hch_eq, le_antisymm hds_le (hds0 i t)⟩

/-- If no PV system is installed at bus `i` (`x.nuPv i = 0`), then the installed PV capacity
`x.gammaPv i` vanishes and PV generation `y.pv i t` vanishes whenever `0 ≤ G.pvAvail t`. -/
theorem pv_inactive_of_nuPv_eq_zero [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hx : IsInvestmentFeasible G x) (hy : IsContinuousDispatchFeasible G x y)
    {i : B} (hnu : x.nuPv i = 0) (t : Fin T) :
    x.gammaPv i = 0 ∧ (0 ≤ G.pvAvail t → y.pv i t = 0) := by
  have hcap_bounds := hx.2.2.1 i
  rw [hnu, mul_zero, mul_zero] at hcap_bounds
  have hgamma : x.gammaPv i = 0 := le_antisymm hcap_bounds.2 hcap_bounds.1
  rcases hy with ⟨-, -, -, -, -, -, -, -, -, hpv, -, -, -, -, -, -, -, hpv0, -⟩
  refine ⟨hgamma, fun _ ↦ ?_⟩
  have hpv_le : y.pv i t ≤ 0 := by
    have h := hpv i t
    rwa [hgamma, mul_zero] at h
  exact le_antisymm hpv_le (hpv0 i t)

private lemma soc_eq_init_add_sum_nat [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (i : B) :
    ∀ (n : ℕ) (hn : n < T),
      y.soc i ⟨n, hn⟩ = G.socInit * x.gammaBat i +
        ∑ k ∈ Finset.range (n + 1),
          if hk : k < T then
            (G.effCh * y.ch i ⟨k, hk⟩ - y.ds i ⟨k, hk⟩ / G.effDs) * G.deltaT
          else 0
  | 0, hn => by
    rw [Finset.range_one, Finset.sum_singleton]
    split_ifs
    exact hy.2.2.2.2.2.2.2.2.2.2.1 i hn
  | n + 1, hn => by
    have hn' : n < T := Nat.lt_of_succ_lt hn
    have hstep := hy.2.2.2.2.2.2.2.2.2.2.2.1 i n hn
    rw [hstep, soc_eq_init_add_sum_nat hy i n hn', Finset.sum_range_succ _ (n + 1)]
    split_ifs
    ring

/-- Closed-form telescoping formula for the BESS state of charge `y.soc i t` over
`Finset.range (t.val + 1)` from the initial capacity `G.socInit * x.gammaBat i` and cumulative
net charging energy. -/
theorem soc_eq_init_add_sum [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) (i : B) (t : Fin T) :
    y.soc i t = G.socInit * x.gammaBat i +
      ∑ k ∈ Finset.range (t.val + 1),
        if hk : k < T then
          (G.effCh * y.ch i ⟨k, hk⟩ - y.ds i ⟨k, hk⟩ / G.effDs) * G.deltaT
        else 0 :=
  soc_eq_init_add_sum_nat hy i t.val t.isLt

/-- Uniqueness of branch active/reactive power flows and nodal squared voltages on a radial
line feeder `0 → 1 → ⋯ → n` (`Fin (n + 1)`) with `Optimization.radialFrom n` and
`Optimization.radialTo n`, via `Optimization.isLinDistFlowFeasible_radial_iff`: any two
continuous-feasible dispatch schedules with matching slack voltage and matching net nodal
active/reactive injections at period `t` have identical branch flows and bus voltages. -/
theorem radialFeeder_flow_and_voltage_unique {n : ℕ}
    {G : DistributionGrid (Fin (n + 1)) (Fin n) T R}
    (hfrom : G.fromBus = Optimization.radialFrom n)
    (hto : G.toBus = Optimization.radialTo n)
    {x₁ x₂ : InvestmentPlan (Fin (n + 1))}
    {y₁ y₂ : DispatchSchedule (Fin (n + 1)) (Fin n) T}
    (hy₁ : IsContinuousDispatchFeasible G x₁ y₁)
    (hy₂ : IsContinuousDispatchFeasible G x₂ y₂)
    (hvmin : ∀ i : Fin (n + 1), 0 ≤ G.voltMin i)
    (t : Fin T)
    (hv₀ : y₁.v 0 t = y₂.v 0 t)
    (hp : ∀ i : Fin (n + 1), netActiveInj G y₁ i t = netActiveInj G y₂ i t)
    (hq : ∀ i : Fin (n + 1), netReactiveInj G y₁ i t = netReactiveInj G y₂ i t) :
    (fun l ↦ y₁.lineP l t) = (fun l ↦ y₂.lineP l t) ∧
      (fun l ↦ y₁.lineQ l t) = (fun l ↦ y₂.lineQ l t) ∧
      (fun i ↦ y₁.v i t) = (fun i ↦ y₂.v i t) := by
  let sMax₁ : Fin n → ℝ := fun l ↦ |y₁.lineP l t| + |y₁.lineQ l t|
  let sMax₂ : Fin n → ℝ := fun l ↦ |y₂.lineP l t| + |y₂.lineQ l t|
  have hth₁ : Optimization.IsBranchThermalBounded sMax₁
      (fun l ↦ y₁.lineP l t) (fun l ↦ y₁.lineQ l t) := fun l ↦
    ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), by
      nlinarith [sq_abs (y₁.lineP l t), sq_abs (y₁.lineQ l t),
        abs_nonneg (y₁.lineP l t), abs_nonneg (y₁.lineQ l t)]⟩
  have hth₂ : Optimization.IsBranchThermalBounded sMax₂
      (fun l ↦ y₂.lineP l t) (fun l ↦ y₂.lineQ l t) := fun l ↦
    ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), by
      nlinarith [sq_abs (y₂.lineP l t), sq_abs (y₂.lineQ l t),
        abs_nonneg (y₂.lineP l t), abs_nonneg (y₂.lineQ l t)]⟩
  have hlin₁ : Optimization.IsLinDistFlowFeasible (Optimization.radialFrom n)
      (Optimization.radialTo n) 0 (y₁.v 0 t) G.lineRes G.lineReact sMax₁
      G.voltMin G.voltMax (fun i ↦ netActiveInj G y₁ i t) (fun i ↦ netReactiveInj G y₁ i t)
      (fun l ↦ y₁.lineP l t) (fun l ↦ y₁.lineQ l t) (fun i ↦ y₁.v i t) := by
    rw [← hfrom, ← hto]
    exact hy₁.to_isLinDistFlowFeasible_of_thermal hvmin t sMax₁ hth₁ 0
  have hlin₂ : Optimization.IsLinDistFlowFeasible (Optimization.radialFrom n)
      (Optimization.radialTo n) 0 (y₁.v 0 t) G.lineRes G.lineReact sMax₂
      G.voltMin G.voltMax (fun i ↦ netActiveInj G y₁ i t) (fun i ↦ netReactiveInj G y₁ i t)
      (fun l ↦ y₂.lineP l t) (fun l ↦ y₂.lineQ l t) (fun i ↦ y₂.v i t) := by
    have hp_fun : (fun i ↦ netActiveInj G y₂ i t) = fun i ↦ netActiveInj G y₁ i t :=
      funext fun i ↦ (hp i).symm
    have hq_fun : (fun i ↦ netReactiveInj G y₂ i t) = fun i ↦ netReactiveInj G y₁ i t :=
      funext fun i ↦ (hq i).symm
    rw [← hfrom, ← hto, hv₀, ← hp_fun, ← hq_fun]
    exact hy₂.to_isLinDistFlowFeasible_of_thermal hvmin t sMax₂ hth₂ 0
  rw [Optimization.isLinDistFlowFeasible_radial_iff] at hlin₁ hlin₂
  exact ⟨hlin₁.1.trans hlin₂.1.symm, hlin₁.2.1.trans hlin₂.2.1.symm,
    hlin₁.2.2.1.trans hlin₂.2.2.1.symm⟩

private lemma combo_const {a b c : ℝ} (hab : a + b = 1) : a * c + b * c = c := by
  rw [← add_mul, hab, one_mul]

private lemma combo_le {a b x₁ x₂ c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ c) (h₂ : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c :=
  (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans_eq
    (combo_const hab)

private lemma le_combo {a b c x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : c ≤ x₁) (h₂ : c ≤ x₂) : c ≤ a * x₁ + b * x₂ :=
  (combo_const hab).symm.trans_le
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))

/-- Convex combination of two continuous-feasible dispatch schedules sharing the same charging-mode
indicators `y₁.w = y₂.w`. -/
theorem IsContinuousDispatchFeasible.convex_combo [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y₁ y₂ : DispatchSchedule B L T}
    (hy₁ : IsContinuousDispatchFeasible G x y₁)
    (hy₂ : IsContinuousDispatchFeasible G x y₂)
    (hw : y₁.w = y₂.w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsContinuousDispatchFeasible G x {
      pg := a • y₁.pg + b • y₂.pg
      pv := a • y₁.pv + b • y₂.pv
      ch := a • y₁.ch + b • y₂.ch
      ds := a • y₁.ds + b • y₂.ds
      soc := a • y₁.soc + b • y₂.soc
      v := a • y₁.v + b • y₂.v
      angle := a • y₁.angle + b • y₂.angle
      w := y₁.w
      qg := a • y₁.qg + b • y₂.qg
      lineP := a • y₁.lineP + b • y₂.lineP
      lineQ := a • y₁.lineQ + b • y₂.lineQ
    } := by
  rcases hy₁ with ⟨hp₁, hq₁, hpg₁, hqg₁, hv₁, hohm₁, hth₁, hang₁, hangB₁, hpv₁, hsoc0₁, hsocS₁,
    hsocB₁, hch₁, hds₁, hw₁, hpg0₁, hpv0₁, hch0₁, hds0₁, hsoc00₁, hw01₁⟩
  rcases hy₂ with ⟨hp₂, hq₂, hpg₂, hqg₂, hv₂, hohm₂, hth₂, hang₂, hangB₂, hpv₂, hsoc0₂, hsocS₂,
    hsocB₂, hch₂, hds₂, -, hpg0₂, hpv0₂, hch0₂, hds0₂, hsoc00₂, -⟩
  rw [← hw] at hch₂ hds₂
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ combo_le ha hb hab (hpg₁ i t) (hpg₂ i t),
    fun i t ↦ ⟨le_combo ha hb hab (hqg₁ i t).1 (hqg₂ i t).1,
      combo_le ha hb hab (hqg₁ i t).2 (hqg₂ i t).2⟩,
    fun i t ↦ ⟨le_combo ha hb hab (hv₁ i t).1 (hv₂ i t).1,
      combo_le ha hb hab (hv₁ i t).2 (hv₂ i t).2⟩,
    fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_,
    fun i t ↦ ⟨le_combo ha hb hab (hangB₁ i t).1 (hangB₂ i t).1,
      combo_le ha hb hab (hangB₁ i t).2 (hangB₂ i t).2⟩,
    fun i t ↦ combo_le ha hb hab (hpv₁ i t) (hpv₂ i t),
    fun i ht ↦ ?_, fun i t ht ↦ ?_,
    fun i t ↦ ⟨le_combo ha hb hab (hsocB₁ i t).1 (hsocB₂ i t).1,
      combo_le ha hb hab (hsocB₁ i t).2 (hsocB₂ i t).2⟩,
    fun i t ↦ combo_le ha hb hab (hch₁ i t) (hch₂ i t),
    fun i t ↦ combo_le ha hb hab (hds₁ i t) (hds₂ i t),
    hw₁,
    fun i t ↦ add_nonneg (mul_nonneg ha (hpg0₁ i t)) (mul_nonneg hb (hpg0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hpv0₁ i t)) (mul_nonneg hb (hpv0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hch0₁ i t)) (mul_nonneg hb (hch0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hds0₁ i t)) (mul_nonneg hb (hds0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hsoc00₁ i t)) (mul_nonneg hb (hsoc00₂ i t)),
    hw01₁⟩
  · have h1 := hp₁ i t
    have h2 := hp₂ i t
    simp only [netActiveInj_apply] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ l with G.fromBus l = i, y₁.lineP l t +
          b * ∑ l with G.fromBus l = i, y₂.lineP l t -
          (a * ∑ l with G.toBus l = i, y₁.lineP l t +
            b * ∑ l with G.toBus l = i, y₂.lineP l t)
        = a * (∑ l with G.fromBus l = i, y₁.lineP l t -
            ∑ l with G.toBus l = i, y₁.lineP l t) +
          b * (∑ l with G.fromBus l = i, y₂.lineP l t -
            ∑ l with G.toBus l = i, y₂.lineP l t) := by ring
      _ = a * (y₁.pg i t + y₁.pv i t - G.loadP i t + y₁.ds i t - y₁.ch i t) +
          b * (y₂.pg i t + y₂.pv i t - G.loadP i t + y₂.ds i t - y₂.ch i t) := by rw [h1, h2]
      _ = (a * y₁.pg i t + b * y₂.pg i t) + (a * y₁.pv i t + b * y₂.pv i t) -
          (a * G.loadP i t + b * G.loadP i t) +
          (a * y₁.ds i t + b * y₂.ds i t) - (a * y₁.ch i t + b * y₂.ch i t) := by ring
      _ = _ := by rw [combo_const hab]
  · have h1 := hq₁ i t
    have h2 := hq₂ i t
    simp only [netReactiveInj_apply] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ l with G.fromBus l = i, y₁.lineQ l t +
          b * ∑ l with G.fromBus l = i, y₂.lineQ l t -
          (a * ∑ l with G.toBus l = i, y₁.lineQ l t +
            b * ∑ l with G.toBus l = i, y₂.lineQ l t)
        = a * (∑ l with G.fromBus l = i, y₁.lineQ l t -
            ∑ l with G.toBus l = i, y₁.lineQ l t) +
          b * (∑ l with G.fromBus l = i, y₂.lineQ l t -
            ∑ l with G.toBus l = i, y₂.lineQ l t) := by ring
      _ = a * (y₁.qg i t - G.loadQ i t) + b * (y₂.qg i t - G.loadQ i t) := by rw [h1, h2]
      _ = (a * y₁.qg i t + b * y₂.qg i t) - (a * G.loadQ i t + b * G.loadQ i t) := by ring
      _ = _ := by rw [combo_const hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hohm₁ l t, hohm₂ l t]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hth₁ l t r) ha)
      (mul_le_mul_of_nonneg_left (hth₂ l t r) hb)
    have hlin : (a * y₁.lineP l t + b * y₂.lineP l t) * G.thermA r +
        (a * y₁.lineQ l t + b * y₂.lineQ l t) * G.thermB r +
        G.lineSmax l * G.thermC r =
        a * (y₁.lineP l t * G.thermA r + y₁.lineQ l t * G.thermB r +
          G.lineSmax l * G.thermC r) +
        b * (y₂.lineP l t * G.thermA r + y₂.lineQ l t * G.thermB r +
          G.lineSmax l * G.thermC r) := by
      calc (a * y₁.lineP l t + b * y₂.lineP l t) * G.thermA r +
            (a * y₁.lineQ l t + b * y₂.lineQ l t) * G.thermB r +
            G.lineSmax l * G.thermC r
          = (a * y₁.lineP l t + b * y₂.lineP l t) * G.thermA r +
            (a * y₁.lineQ l t + b * y₂.lineQ l t) * G.thermB r +
            (a + b) * (G.lineSmax l * G.thermC r) := by rw [hab, one_mul]
        _ = _ := by ring
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * y₁.angle (G.fromBus l) t + b * y₂.angle (G.fromBus l) t -
          (a * y₁.angle (G.toBus l) t + b * y₂.angle (G.toBus l) t)
        = a * (y₁.angle (G.fromBus l) t - y₁.angle (G.toBus l) t) +
          b * (y₂.angle (G.fromBus l) t - y₂.angle (G.toBus l) t) := by ring
      _ = a * (G.lineReact l * y₁.lineP l t - G.lineRes l * y₁.lineQ l t) +
          b * (G.lineReact l * y₂.lineP l t - G.lineRes l * y₂.lineQ l t) := by
            rw [hang₁ l t, hang₂ l t]
      _ = _ := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsoc0₁ i ht, hsoc0₂ i ht]
    calc a * (G.socInit * x.gammaBat i +
            (G.effCh * y₁.ch i ⟨0, ht⟩ - y₁.ds i ⟨0, ht⟩ / G.effDs) * G.deltaT) +
          b * (G.socInit * x.gammaBat i +
            (G.effCh * y₂.ch i ⟨0, ht⟩ - y₂.ds i ⟨0, ht⟩ / G.effDs) * G.deltaT)
        = (a + b) * (G.socInit * x.gammaBat i) +
          (G.effCh * (a * y₁.ch i ⟨0, ht⟩ + b * y₂.ch i ⟨0, ht⟩) -
            (a * y₁.ds i ⟨0, ht⟩ + b * y₂.ds i ⟨0, ht⟩) / G.effDs) * G.deltaT := by ring
      _ = _ := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsocS₁ i t ht, hsocS₂ i t ht]
    ring

/-- Convexity of the continuous-relaxation dispatch feasible set for fixed first-stage investment
`x` and fixed charging-mode indicators `w`. -/
theorem convex_isContinuousDispatchFeasible_fixed_w [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Convex ℝ { z : ContinuousDispatch B L T |
      IsContinuousDispatchFeasible G x (DispatchSchedule.ofContinuous w z) } := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  exact hz₁.convex_combo hz₂ rfl ha hb hab

/-! ### 4. Concrete Two-Bus Two-Period Benchmark Witness -/

/-- Non-degenerate two-bus (`Fin 2`), one-line (`Fin 1`), two-period (`Fin 2`) radial distribution
network witness with active PV generation, BESS charging in period `0` and discharging in period
`1`, positive resistive-inductive voltage drop, and explicit objective evaluation. -/
theorem twoBus_detFeasible_witness :
    let G : DistributionGrid (Fin 2) (Fin 1) 2 (Fin 4) := {
      fromBus := Optimization.radialFrom 1
      toBus := Optimization.radialTo 1
      lineRes := ![1 / 10]
      lineReact := ![1 / 10]
      thermA := ![1, -1, 0, 0]
      thermB := ![0, 0, 1, -1]
      thermC := ![-1, -1, -1, -1]
      lineSmax := ![10]
      loadP := ![ ![0, 0], ![1, 2] ]
      loadQ := ![ ![0, 0], ![0, 0] ]
      genPmax := ![10, 0]
      genQmin := ![-10, 0]
      genQmax := ![10, 0]
      voltMin := ![3 / 4, 3 / 4]
      voltMax := ![5 / 4, 5 / 4]
      angleMin := ![-1, -1]
      angleMax := ![1, 1]
      pvAvail := ![2, 0]
      socMin := 1 / 5
      socMax := 1
      socInit := 1 / 2
      effCh := 1
      effDs := 1
      maxBatPower := 2
      deltaT := 1
      capMin := 1 / 2
      capMax := 5
      maxPvCount := 1
      maxBatCount := 1
      pvMargCost := ![100, 100]
      pvInstCost := ![50, 50]
      batMargCost := ![80, 80]
      batInstCost := ![40, 40]
      gridPrice := ![ ![10, 20], ![10, 20] ]
      pvOpCost := 1
      batOpCost := 2
    }
    let x : InvestmentPlan (Fin 2) := {
      nuPv := ![0, 1]
      nuBat := ![0, 1]
      gammaPv := ![0, 1]
      gammaBat := ![0, 2]
    }
    let y : DispatchSchedule (Fin 2) (Fin 1) 2 := {
      pg := ![ ![0, 1], ![0, 0] ]
      pv := ![ ![0, 0], ![2, 0] ]
      ch := ![ ![0, 0], ![1, 0] ]
      ds := ![ ![0, 0], ![0, 1] ]
      soc := ![ ![0, 0], ![2, 1] ]
      v := ![ ![1, 1], ![1, 4 / 5] ]
      angle := ![ ![0, 1 / 10], ![0, 0] ]
      w := ![ ![0, 0], ![1, 0] ]
      qg := ![ ![0, 0], ![0, 0] ]
      lineP := ![ ![0, 1] ]
      lineQ := ![ ![0, 0] ]
    }
    IsDetFeasible G x y ∧ detObj G x y = 374 := by
  intro G x y
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
    · fin_cases i
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
    · fin_cases i <;> simp [G, x]; norm_num
    · simp [G, x, Fin.sum_univ_two]
    · fin_cases i <;> simp [G, x]; norm_num
    · simp [G, x, Fin.sum_univ_two]
  · refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i ht ↦ ?_,
      fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i <;> fin_cases t <;> simp [G, y, netActiveInj_apply, Fin.ext_iff]
      all_goals norm_num
    · fin_cases i <;> fin_cases t <;>
        simp [G, y, netReactiveInj_apply, Finset.filter_eq']
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
      all_goals norm_num
    · fin_cases l; fin_cases t <;> simp [G, y]; norm_num
    · fin_cases l; fin_cases t <;> fin_cases r <;> simp [G, y]; norm_num
    · fin_cases l; fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
      norm_num
    · fin_cases i <;> fin_cases t <;> simp [G, x, y]
    · fin_cases i <;> simp [G, x, y]; norm_num
    · obtain rfl : t = 0 := by omega
      fin_cases i <;> simp [G, y]; norm_num
    · fin_cases i <;> fin_cases t <;> simp [G, x, y]
      all_goals norm_num
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, x, y]
    · fin_cases i <;> fin_cases t <;> simp [x, y]
    · fin_cases i <;> fin_cases t <;> simp [y]
    · fin_cases i <;> fin_cases t <;> simp [y]
    · fin_cases i <;> fin_cases t <;> simp [y]
    · fin_cases i <;> fin_cases t <;> simp [y]
    · fin_cases i <;> fin_cases t <;> simp [y]
    · fin_cases i <;> fin_cases t <;> simp [y]
  · intro i t
    fin_cases i <;> fin_cases t
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  · simp [detObj_eq, totalInvCost_eq, totalOpCost_eq, busInvCost_apply, slotOpCost_apply,
      Fin.sum_univ_two, G, x, y]
    norm_num

end Theorems

end Papers.arxiv_2503_17839
