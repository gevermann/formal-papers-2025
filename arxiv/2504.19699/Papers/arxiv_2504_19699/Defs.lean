module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin, "Optimal
   Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error",
   arXiv:2504.19699, https://arxiv.org/abs/2504.19699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Core Definitions for Optimal VPP Investment Planning via TSA

Formal definitions for the full-scale Mixed-Integer Linear Programming (MILP) investment planning
model, the cluster-aggregated MILP model via `Finpartition`, the operational decomposition, and
the iterative Time Series Aggregation (TSA) state machine.

## Main declarations

- **Carriers and topologies**: `VppInstance`, `VppSchedule`, `FirstStageInv`, `PeriodDispatch`,
  `VppSchedule.toProd`, `VppSchedule.ofProd`, `vppScheduleHomeomorph`, `PeriodDispatch.toProd`,
  `PeriodDispatch.ofProd`, `periodDispatchHomeomorph`, `FirstStageInv.ofSchedule`,
  `VppSchedule.periodDispatch`, `VppSchedule.ofStages`.
- **Full-scale MILP**: `invCostTerm`, `IsInvFeasible`, `fullScaleObj`, `IsFullScaleFeasible`,
  `fullScaleFeasibleSet`, `fullScaleOptVal`, `zeroDispatch`, `IsFullScaleNonnegNsFeasible`,
  `fullScaleNonnegNsFeasibleSet`, `fullScaleNonnegNsOptVal`, `toFullScaleProgram`.
- **Aggregated MILP**: `aggDemand`, `aggCapFactor`, `aggregateSchedule`, `aggObj`,
  `IsAggFeasible`, `aggFeasibleSet`, `aggOptVal`, `aggZeroDispatch`,
  `IsAggNonnegNsFeasible`, `aggNonnegNsFeasibleSet`, `aggNonnegNsOptVal`, `toAggProgram`.
- **Operational optimization**: `periodOpObj`, `IsPeriodOpFeasible`, `periodOpFeasibleSet`,
  `periodOpOptVal`, `IsOpFeasible`, `opObj`, `opFeasibleSet`, `opOptVal`,
  `IsPeriodOpNonnegNsFeasible`, `periodOpNonnegNsFeasibleSet`, `periodOpNonnegNsOptVal`,
  `IsOpNonnegNsFeasible`, `opNonnegNsFeasibleSet`, `opNonnegNsOptVal`.
- **Algorithm 1 state machine**: `TsaParams`, `TsaState`, `initTsaState`, `tsaLoopCond`,
  `tsaRelGap`, `clusterCountUpdate`, `IsTsaStep`, `IsTsaRun`, `IsTsaNonnegNsStep`,
  `IsTsaNonnegNsRun`.

## Source correspondence

- Equations `(1)` and `(2a)`–`(2c)`: `VppInstance`, `VppSchedule`, `fullScaleObj`,
  `IsFullScaleFeasible`, `fullScaleOptVal`.
- Equations `(3a)`–`(3d)` (`\label{full_aggregated_variables_relationship1}`–
  `\label{full_aggregated_variables_relationship4}`): `aggregateSchedule`.
- Equations `(4)` and `(5a)`–`(5c)`: `aggObj`, `IsAggFeasible`, `aggOptVal`.
- Section 2.4 operational optimization: `FirstStageInv`,
  `PeriodDispatch`, `periodOpObj`, `IsPeriodOpFeasible`, `periodOpOptVal`, `opObj`,
  `IsOpFeasible`, `opOptVal`.
- Equation `(7)` and Algorithm 1:
  `TsaParams`, `TsaState`, `initTsaState`, `tsaLoopCond`, `tsaRelGap`, `clusterCountUpdate`,
  `IsTsaStep`, `IsTsaRun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Problem parameters, schedule carriers, and topologies -/

section Carriers

/-- Parameters of a Virtual Power Plant (VPP) investment planning instance with generator set `G`
and planning horizon `T`. -/
@[ext]
structure VppInstance (G T : Type*) where
  /-- Capital investment cost `C^{inv}_g` (€/MW) for generator `g`. -/
  invCost : G → ℝ
  /-- Operational generation cost `C^{op}_g` (€/MWh) for generator `g`. -/
  opCost : G → ℝ
  /-- Penalty cost `C^{ns}` (€/MWh) for non-supplied energy demand. -/
  nsCost : ℝ
  /-- Capacity factor `F_{g,t}` of generator `g` at period `t`. -/
  capFactor : G → T → ℝ
  /-- Energy demand `D_t` (MWh) at period `t`. -/
  demand : T → ℝ
  /-- Minimum allowable installed capacity `\underline{X}_g` (MW) for generator `g`. -/
  capMin : G → ℝ
  /-- Maximum allowable installed capacity `\overline{X}_g` (MW) for generator `g`. -/
  capMax : G → ℝ
  /-- Sampling period duration `Δ` (hours). -/
  delta : ℝ

/-- Decision variables `{x_g, b_g, p_{g,i}, d^{ns}_i}` of a VPP investment-and-dispatch schedule
with generators `G` and temporal/cluster index type `ι`. -/
@[ext]
structure VppSchedule (G ι : Type*) where
  /-- Installed capacity `x_g` (MW) of generator `g`. -/
  cap : G → ℝ
  /-- Binary commitment variable `b_g ∈ {0, 1}` of generator `g`. -/
  built : G → ℝ
  /-- Power generation `p_{g,i}` (MW) of generator `g` at index `i`. -/
  power : G → ι → ℝ
  /-- Non-supplied energy demand `d^{ns}_i` (MWh) at index `i`. -/
  unserved : ι → ℝ

/-- First-stage here-and-now investment variables `{x_g, b_g}` of a VPP plan. -/
@[ext]
structure FirstStageInv (G : Type*) where
  /-- Installed capacity `x_g` (MW) of generator `g`. -/
  cap : G → ℝ
  /-- Binary commitment variable `b_g ∈ {0, 1}` of generator `g`. -/
  built : G → ℝ

/-- Second-stage wait-and-see operational dispatch `{p_g, d^{ns}}` in a single period. -/
@[ext]
structure PeriodDispatch (G : Type*) where
  /-- Power generation `p_g` (MW) of generator `g`. -/
  power : G → ℝ
  /-- Non-supplied energy demand `d^{ns}` (MWh). -/
  unserved : ℝ

namespace VppSchedule

variable {G ι : Type*}

/-- Embeds a `VppSchedule` into its underlying Cartesian product of real function spaces. -/
def toProd (z : VppSchedule G ι) : (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ) :=
  (z.cap, z.built, z.power, z.unserved)

/-- Reconstructs a `VppSchedule` from its Cartesian product coordinates. -/
def ofProd (p : (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ)) : VppSchedule G ι :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

@[simp, grind =] lemma toProd_apply (z : VppSchedule G ι) :
    z.toProd = (z.cap, z.built, z.power, z.unserved) := rfl

@[simp, grind =] lemma ofProd_apply (p : (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ)) :
    ofProd p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

lemma ofProd_toProd (z : VppSchedule G ι) : ofProd z.toProd = z := rfl

lemma toProd_ofProd (p : (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ)) :
    (ofProd p).toProd = p := rfl

/-- Canonical equivalence between `VppSchedule G ι` and its product coordinate space. -/
def toProdEquiv : VppSchedule G ι ≃ (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ) where
  toFun := toProd
  invFun := ofProd
  left_inv := ofProd_toProd
  right_inv := toProd_ofProd

instance instTopologicalSpace : TopologicalSpace (VppSchedule G ι) :=
  TopologicalSpace.induced toProd inferInstance

lemma isInducing_toProd : Topology.IsInducing (toProd : VppSchedule G ι → _) := ⟨rfl⟩

/-- Extracts the period-`i` (or cluster-`i`) operational dispatch from a schedule `z`. -/
def periodDispatch (z : VppSchedule G ι) (i : ι) : PeriodDispatch G :=
  ⟨fun g ↦ z.power g i, z.unserved i⟩

lemma periodDispatch_def (z : VppSchedule G ι) (i : ι) :
    z.periodDispatch i = ⟨fun g ↦ z.power g i, z.unserved i⟩ := rfl

@[simp, grind =] lemma periodDispatch_power (z : VppSchedule G ι) (i : ι) (g : G) :
    (z.periodDispatch i).power g = z.power g i := rfl

@[simp, grind =] lemma periodDispatch_unserved (z : VppSchedule G ι) (i : ι) :
    (z.periodDispatch i).unserved = z.unserved i := rfl

/-- Assembles a full `VppSchedule` from first-stage investment decisions `inv` and second-stage
per-period dispatches `disp`. -/
def ofStages (inv : FirstStageInv G) (disp : ι → PeriodDispatch G) : VppSchedule G ι :=
  ⟨inv.cap, inv.built, fun g i ↦ (disp i).power g, fun i ↦ (disp i).unserved⟩

lemma ofStages_def (inv : FirstStageInv G) (disp : ι → PeriodDispatch G) :
    ofStages inv disp =
      ⟨inv.cap, inv.built, fun g i ↦ (disp i).power g, fun i ↦ (disp i).unserved⟩ :=
  rfl

@[simp, grind =] lemma ofStages_cap (inv : FirstStageInv G) (disp : ι → PeriodDispatch G) :
    (ofStages inv disp).cap = inv.cap := rfl

@[simp, grind =] lemma ofStages_built (inv : FirstStageInv G) (disp : ι → PeriodDispatch G) :
    (ofStages inv disp).built = inv.built := rfl

@[simp, grind =] lemma ofStages_power (inv : FirstStageInv G) (disp : ι → PeriodDispatch G)
    (g : G) (i : ι) : (ofStages inv disp).power g i = (disp i).power g := rfl

@[simp, grind =] lemma ofStages_unserved (inv : FirstStageInv G) (disp : ι → PeriodDispatch G)
    (i : ι) : (ofStages inv disp).unserved i = (disp i).unserved := rfl

@[simp, grind =] lemma periodDispatch_ofStages (inv : FirstStageInv G)
    (disp : ι → PeriodDispatch G) (i : ι) : (ofStages inv disp).periodDispatch i = disp i := by
  ext <;> simp

lemma continuous_toProd : Continuous (toProd : VppSchedule G ι → _) :=
  isInducing_toProd.continuous

lemma continuous_ofProd : Continuous (ofProd : _ → VppSchedule G ι) :=
  isInducing_toProd.continuous_iff.mpr continuous_id

lemma continuous_cap (g : G) : Continuous (fun z : VppSchedule G ι ↦ z.cap g) :=
  (continuous_apply g).comp (continuous_fst.comp continuous_toProd)

lemma continuous_built (g : G) : Continuous (fun z : VppSchedule G ι ↦ z.built g) :=
  (continuous_apply g).comp (continuous_fst.comp (continuous_snd.comp continuous_toProd))

lemma continuous_power (g : G) (i : ι) : Continuous (fun z : VppSchedule G ι ↦ z.power g i) :=
  (continuous_apply i).comp
    ((continuous_apply g).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_toProd))))

lemma continuous_unserved (i : ι) : Continuous (fun z : VppSchedule G ι ↦ z.unserved i) :=
  (continuous_apply i).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_toProd)))

end VppSchedule

/-- Canonical homeomorphism between `VppSchedule G ι` and
`(G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ)`. -/
def vppScheduleHomeomorph (G ι : Type*) :
    VppSchedule G ι ≃ₜ (G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ) where
  toEquiv := VppSchedule.toProdEquiv
  continuous_toFun := VppSchedule.continuous_toProd
  continuous_invFun := VppSchedule.continuous_ofProd

namespace FirstStageInv

/-- Extracts first-stage investment variables `(x, b)` from a `VppSchedule`. -/
def ofSchedule {G ι : Type*} (z : VppSchedule G ι) : FirstStageInv G :=
  ⟨z.cap, z.built⟩

lemma ofSchedule_def {G ι : Type*} (z : VppSchedule G ι) :
    ofSchedule z = ⟨z.cap, z.built⟩ := rfl

@[simp, grind =] lemma ofSchedule_cap {G ι : Type*} (z : VppSchedule G ι) :
    (ofSchedule z).cap = z.cap := rfl

@[simp, grind =] lemma ofSchedule_built {G ι : Type*} (z : VppSchedule G ι) :
    (ofSchedule z).built = z.built := rfl

@[simp, grind =] lemma ofSchedule_ofStages {G ι : Type*} (inv : FirstStageInv G)
    (disp : ι → PeriodDispatch G) : ofSchedule (VppSchedule.ofStages inv disp) = inv := rfl

end FirstStageInv

@[simp, grind =] lemma VppSchedule.ofStages_ofSchedule_periodDispatch {G ι : Type*}
    (z : VppSchedule G ι) :
    VppSchedule.ofStages (FirstStageInv.ofSchedule z) (fun i ↦ z.periodDispatch i) = z := by
  ext <;> simp

namespace PeriodDispatch

variable {G : Type*}

/-- Embeds a `PeriodDispatch` into `(G → ℝ) × ℝ`. -/
def toProd (d : PeriodDispatch G) : (G → ℝ) × ℝ :=
  (d.power, d.unserved)

/-- Reconstructs a `PeriodDispatch` from `(G → ℝ) × ℝ`. -/
def ofProd (p : (G → ℝ) × ℝ) : PeriodDispatch G :=
  ⟨p.1, p.2⟩

@[simp, grind =] lemma toProd_apply (d : PeriodDispatch G) :
    d.toProd = (d.power, d.unserved) := rfl

@[simp, grind =] lemma ofProd_apply (p : (G → ℝ) × ℝ) :
    ofProd p = ⟨p.1, p.2⟩ := rfl

lemma ofProd_toProd (d : PeriodDispatch G) : ofProd d.toProd = d := rfl

lemma toProd_ofProd (p : (G → ℝ) × ℝ) : (ofProd p).toProd = p := rfl

/-- Canonical equivalence between `PeriodDispatch G` and `(G → ℝ) × ℝ`. -/
def toProdEquiv : PeriodDispatch G ≃ (G → ℝ) × ℝ where
  toFun := toProd
  invFun := ofProd
  left_inv := ofProd_toProd
  right_inv := toProd_ofProd

instance instTopologicalSpace : TopologicalSpace (PeriodDispatch G) :=
  TopologicalSpace.induced toProd inferInstance

lemma isInducing_toProd : Topology.IsInducing (toProd : PeriodDispatch G → _) := ⟨rfl⟩

lemma continuous_toProd : Continuous (toProd : PeriodDispatch G → _) :=
  isInducing_toProd.continuous

lemma continuous_ofProd : Continuous (ofProd : _ → PeriodDispatch G) :=
  isInducing_toProd.continuous_iff.mpr continuous_id

lemma continuous_power (g : G) : Continuous (fun d : PeriodDispatch G ↦ d.power g) :=
  (continuous_apply g).comp (continuous_fst.comp continuous_toProd)

lemma continuous_unserved : Continuous (fun d : PeriodDispatch G ↦ d.unserved) :=
  continuous_snd.comp continuous_toProd

end PeriodDispatch

/-- Canonical homeomorphism between `PeriodDispatch G` and `(G → ℝ) × ℝ`. -/
def periodDispatchHomeomorph (G : Type*) : PeriodDispatch G ≃ₜ (G → ℝ) × ℝ where
  toEquiv := PeriodDispatch.toProdEquiv
  continuous_toFun := PeriodDispatch.continuous_toProd
  continuous_invFun := PeriodDispatch.continuous_ofProd

end Carriers

/-! ### 2. Full-scale MILP optimization model -/

section FullScaleModel

variable {G T : Type*}

/-- Capital investment cost term `∑_{g ∈ G} C^{inv}_g x_g`. -/
def invCostTerm [Fintype G] (inst : VppInstance G T) (cap : G → ℝ) : ℝ :=
  ∑ g : G, inst.invCost g * cap g

lemma invCostTerm_def [Fintype G] (inst : VppInstance G T) (cap : G → ℝ) :
    invCostTerm inst cap = ∑ g : G, inst.invCost g * cap g := rfl

@[simp, grind =] lemma invCostTerm_apply [Fintype G] (inst : VppInstance G T) (cap : G → ℝ) :
    invCostTerm inst cap = ∑ g : G, inst.invCost g * cap g := rfl

/-- First-stage investment feasibility `(2c)` plus binarity `b_g ∈ {0, 1}`:
`IsBinaryVec inv.built` and `∀ g, b_g \underline{X}_g ≤ x_g ≤ b_g \overline{X}_g`. -/
def IsInvFeasible (inst : VppInstance G T) (inv : FirstStageInv G) : Prop :=
  Optimization.IsBinaryVec inv.built ∧
    ∀ g : G, inv.built g * inst.capMin g ≤ inv.cap g ∧ inv.cap g ≤ inv.built g * inst.capMax g

lemma isInvFeasible_def (inst : VppInstance G T) (inv : FirstStageInv G) :
    IsInvFeasible inst inv = (Optimization.IsBinaryVec inv.built ∧
      ∀ g : G, inv.built g * inst.capMin g ≤ inv.cap g ∧ inv.cap g ≤ inv.built g * inst.capMax g) :=
  rfl

@[simp, grind =] lemma isInvFeasible_iff {inst : VppInstance G T} {inv : FirstStageInv G} :
    IsInvFeasible inst inv ↔ Optimization.IsBinaryVec inv.built ∧
      ∀ g : G, inv.built g * inst.capMin g ≤ inv.cap g ∧ inv.cap g ≤ inv.built g * inst.capMax g :=
  Iff.rfl

/-- Objective function `J(z)` of the full-scale VPP investment planning model (Equation `(1)`). -/
def fullScaleObj [Fintype G] [Fintype T] (inst : VppInstance G T) (z : VppSchedule G T) : ℝ :=
  invCostTerm inst z.cap +
    ∑ t : T, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) + inst.nsCost * z.unserved t)

lemma fullScaleObj_def [Fintype G] [Fintype T] (inst : VppInstance G T) (z : VppSchedule G T) :
    fullScaleObj inst z = invCostTerm inst z.cap +
      ∑ t : T, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) +
        inst.nsCost * z.unserved t) := rfl

@[simp, grind =] lemma fullScaleObj_apply [Fintype G] [Fintype T] (inst : VppInstance G T)
    (z : VppSchedule G T) :
    fullScaleObj inst z = invCostTerm inst z.cap +
      ∑ t : T, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) +
        inst.nsCost * z.unserved t) := rfl

/-- Feasibility of `z : VppSchedule G T` in the full-scale MILP model (Equations `(2a)`–`(2c)`
and `b_g ∈ {0, 1}`). -/
def IsFullScaleFeasible [Fintype G] (inst : VppInstance G T) (z : VppSchedule G T) : Prop :=
  (∀ t : T, (∑ g : G, z.power g t * inst.delta) + z.unserved t = inst.demand t) ∧
    (∀ g : G, ∀ t : T, 0 ≤ z.power g t ∧ z.power g t ≤ inst.capFactor g t * z.cap g) ∧
    IsInvFeasible inst (FirstStageInv.ofSchedule z)

lemma isFullScaleFeasible_def [Fintype G] (inst : VppInstance G T) (z : VppSchedule G T) :
    IsFullScaleFeasible inst z =
      ((∀ t : T, (∑ g : G, z.power g t * inst.delta) + z.unserved t = inst.demand t) ∧
        (∀ g : G, ∀ t : T, 0 ≤ z.power g t ∧ z.power g t ≤ inst.capFactor g t * z.cap g) ∧
        IsInvFeasible inst (FirstStageInv.ofSchedule z)) := rfl

@[simp, grind =] lemma isFullScaleFeasible_iff [Fintype G] {inst : VppInstance G T}
    {z : VppSchedule G T} :
    IsFullScaleFeasible inst z ↔
      (∀ t : T, (∑ g : G, z.power g t * inst.delta) + z.unserved t = inst.demand t) ∧
        (∀ g : G, ∀ t : T, 0 ≤ z.power g t ∧ z.power g t ≤ inst.capFactor g t * z.cap g) ∧
        IsInvFeasible inst (FirstStageInv.ofSchedule z) := Iff.rfl

/-- Feasible set of the full-scale MILP model `(2)`. -/
def fullScaleFeasibleSet [Fintype G] (inst : VppInstance G T) : Set (VppSchedule G T) :=
  {z | IsFullScaleFeasible inst z}

lemma fullScaleFeasibleSet_def [Fintype G] (inst : VppInstance G T) :
    fullScaleFeasibleSet inst = {z | IsFullScaleFeasible inst z} := rfl

@[simp, grind =] lemma mem_fullScaleFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {z : VppSchedule G T} :
    z ∈ fullScaleFeasibleSet inst ↔ IsFullScaleFeasible inst z := Iff.rfl

/-- Optimal objective value `J^*` of the full-scale MILP model `(2)`. -/
noncomputable def fullScaleOptVal [Fintype G] [Fintype T] (inst : VppInstance G T) : ℝ :=
  sInf (fullScaleObj inst '' fullScaleFeasibleSet inst)

lemma fullScaleOptVal_def [Fintype G] [Fintype T] (inst : VppInstance G T) :
    fullScaleOptVal inst = sInf (fullScaleObj inst '' fullScaleFeasibleSet inst) := rfl

@[simp, grind =] lemma fullScaleOptVal_apply [Fintype G] [Fintype T] (inst : VppInstance G T) :
    fullScaleOptVal inst = sInf (fullScaleObj inst '' fullScaleFeasibleSet inst) := rfl

/-- Zero-investment, zero-dispatch schedule serving all demand via non-supplied energy `D_t`. -/
def zeroDispatch (inst : VppInstance G T) : VppSchedule G T :=
  ⟨0, 0, 0, inst.demand⟩

lemma zeroDispatch_def (inst : VppInstance G T) :
    zeroDispatch inst = ⟨0, 0, 0, inst.demand⟩ := rfl

@[simp, grind =] lemma zeroDispatch_cap (inst : VppInstance G T) :
    (zeroDispatch inst).cap = 0 := rfl
@[simp, grind =] lemma zeroDispatch_built (inst : VppInstance G T) :
    (zeroDispatch inst).built = 0 := rfl
@[simp, grind =] lemma zeroDispatch_power (inst : VppInstance G T) :
    (zeroDispatch inst).power = 0 := rfl
@[simp, grind =] lemma zeroDispatch_unserved (inst : VppInstance G T) :
    (zeroDispatch inst).unserved = inst.demand := rfl

/-- Full-scale feasibility strengthened with nonnegativity `0 ≤ d^{ns}_t` of unserved demand. -/
def IsFullScaleNonnegNsFeasible [Fintype G] (inst : VppInstance G T)
    (z : VppSchedule G T) : Prop :=
  IsFullScaleFeasible inst z ∧ ∀ t : T, 0 ≤ z.unserved t

lemma isFullScaleNonnegNsFeasible_def [Fintype G] (inst : VppInstance G T)
    (z : VppSchedule G T) :
    IsFullScaleNonnegNsFeasible inst z =
      (IsFullScaleFeasible inst z ∧ ∀ t : T, 0 ≤ z.unserved t) := rfl

@[simp, grind =] lemma isFullScaleNonnegNsFeasible_iff [Fintype G] {inst : VppInstance G T}
    {z : VppSchedule G T} :
    IsFullScaleNonnegNsFeasible inst z ↔
      IsFullScaleFeasible inst z ∧ ∀ t : T, 0 ≤ z.unserved t := Iff.rfl

/-- Feasible set of the full-scale MILP with `0 ≤ d^{ns}_t`. -/
def fullScaleNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T) : Set (VppSchedule G T) :=
  {z | IsFullScaleNonnegNsFeasible inst z}

lemma fullScaleNonnegNsFeasibleSet_def [Fintype G] (inst : VppInstance G T) :
    fullScaleNonnegNsFeasibleSet inst = {z | IsFullScaleNonnegNsFeasible inst z} := rfl

@[simp, grind =] lemma mem_fullScaleNonnegNsFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {z : VppSchedule G T} :
    z ∈ fullScaleNonnegNsFeasibleSet inst ↔ IsFullScaleNonnegNsFeasible inst z := Iff.rfl

/-- Optimal objective value of the full-scale MILP with `0 ≤ d^{ns}_t`. -/
noncomputable def fullScaleNonnegNsOptVal [Fintype G] [Fintype T] (inst : VppInstance G T) : ℝ :=
  sInf (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst)

lemma fullScaleNonnegNsOptVal_def [Fintype G] [Fintype T] (inst : VppInstance G T) :
    fullScaleNonnegNsOptVal inst =
      sInf (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst) := rfl

@[simp, grind =] lemma fullScaleNonnegNsOptVal_apply [Fintype G] [Fintype T]
    (inst : VppInstance G T) :
    fullScaleNonnegNsOptVal inst =
      sInf (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst) := rfl

/-- Packages the full-scale VPP model `(1)`–`(2)` as a canonical
`Optimization.MixedBinaryProgram` with binary decision variables `b : G → ℝ` and continuous
variables `(x, p, d^{ns})`. -/
def toFullScaleProgram [Fintype G] [Fintype T] (inst : VppInstance G T) :
    Optimization.MixedBinaryProgram G ((G → ℝ) × (G → T → ℝ) × (T → ℝ)) where
  obj b cont := fullScaleObj inst ⟨cont.1, b, cont.2.1, cont.2.2⟩
  constraintSet := {w |
    (∀ t : T, (∑ g : G, w.2.2.1 g t * inst.delta) + w.2.2.2 t = inst.demand t) ∧
    (∀ g : G, ∀ t : T, 0 ≤ w.2.2.1 g t ∧ w.2.2.1 g t ≤ inst.capFactor g t * w.2.1 g) ∧
    (∀ g : G, w.1 g * inst.capMin g ≤ w.2.1 g ∧ w.2.1 g ≤ w.1 g * inst.capMax g)}

@[simp, grind =] lemma obj_toFullScaleProgram [Fintype G] [Fintype T]
    (inst : VppInstance G T) (z : VppSchedule G T) :
    (toFullScaleProgram inst).obj z.built (z.cap, z.power, z.unserved) = fullScaleObj inst z :=
  rfl

lemma isMIPFeasible_toFullScaleProgram_iff [Fintype G] [Fintype T]
    (inst : VppInstance G T) (z : VppSchedule G T) :
    (toFullScaleProgram inst).IsMIPFeasible z.built (z.cap, z.power, z.unserved) ↔
      IsFullScaleFeasible inst z := by
  simp only [Optimization.MixedBinaryProgram.isMIPFeasible_iff,
    Optimization.MixedBinaryProgram.constraints_iff, toFullScaleProgram, Set.mem_ofPred_eq,
    isFullScaleFeasible_iff, isInvFeasible_iff, FirstStageInv.ofSchedule_cap,
    FirstStageInv.ofSchedule_built]
  tauto

end FullScaleModel

/-! ### 3. Aggregated MILP optimization model via `Finpartition` -/

section AggregatedModel

variable {G T : Type*}

/-- Mean demand `\frac{1}{T_k} \sum_{t ∈ T_k} D_t` on cluster `k`. -/
noncomputable def aggDemand (inst : VppInstance G T) (k : Finset T) : ℝ :=
  (∑ t ∈ k, inst.demand t) / (k.card : ℝ)

lemma aggDemand_def (inst : VppInstance G T) (k : Finset T) :
    aggDemand inst k = (∑ t ∈ k, inst.demand t) / (k.card : ℝ) := rfl

@[simp, grind =] lemma aggDemand_apply (inst : VppInstance G T) (k : Finset T) :
    aggDemand inst k = (∑ t ∈ k, inst.demand t) / (k.card : ℝ) := rfl

/-- Mean capacity factor `\frac{1}{T_k} \sum_{t ∈ T_k} F_{g,t}` of generator `g` on cluster `k`. -/
noncomputable def aggCapFactor (inst : VppInstance G T) (g : G) (k : Finset T) : ℝ :=
  (∑ t ∈ k, inst.capFactor g t) / (k.card : ℝ)

lemma aggCapFactor_def (inst : VppInstance G T) (g : G) (k : Finset T) :
    aggCapFactor inst g k = (∑ t ∈ k, inst.capFactor g t) / (k.card : ℝ) := rfl

@[simp, grind =] lemma aggCapFactor_apply (inst : VppInstance G T) (g : G) (k : Finset T) :
    aggCapFactor inst g k = (∑ t ∈ k, inst.capFactor g t) / (k.card : ℝ) := rfl

section WithPartition

variable [Fintype T] [DecidableEq T]

/-- Cluster-aggregation map `(3a)`–`(3d)` transforming a full-scale schedule `z` over `T` into
an aggregated schedule `\hat{z}` over the clusters `P.parts` of `P`. -/
noncomputable def aggregateSchedule {P : Finpartition (Finset.univ : Finset T)}
    (z : VppSchedule G T) : VppSchedule G P.parts where
  cap := z.cap
  built := z.built
  power g k := (∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ)
  unserved k := (∑ t ∈ k.1, z.unserved t) / (k.1.card : ℝ)

lemma aggregateSchedule_def (P : Finpartition (Finset.univ : Finset T)) (z : VppSchedule G T) :
    aggregateSchedule (P := P) z =
      ⟨z.cap, z.built,
        fun g k ↦ (∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ),
        fun k ↦ (∑ t ∈ k.1, z.unserved t) / (k.1.card : ℝ)⟩ := rfl

@[simp, grind =] lemma aggregateSchedule_cap (P : Finpartition (Finset.univ : Finset T))
    (z : VppSchedule G T) : (aggregateSchedule (P := P) z).cap = z.cap := rfl

@[simp, grind =] lemma aggregateSchedule_built (P : Finpartition (Finset.univ : Finset T))
    (z : VppSchedule G T) : (aggregateSchedule (P := P) z).built = z.built := rfl

@[simp, grind =] lemma aggregateSchedule_power (P : Finpartition (Finset.univ : Finset T))
    (z : VppSchedule G T) (g : G) (k : P.parts) :
    (aggregateSchedule (P := P) z).power g k = (∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ) := rfl

@[simp, grind =] lemma aggregateSchedule_unserved (P : Finpartition (Finset.univ : Finset T))
    (z : VppSchedule G T) (k : P.parts) :
    (aggregateSchedule (P := P) z).unserved k = (∑ t ∈ k.1, z.unserved t) / (k.1.card : ℝ) := rfl

/-- Objective function `\hat{J}(\hat{z})` of the aggregated model (Equation `(4)`). -/
def aggObj [Fintype G] (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) : ℝ :=
  invCostTerm inst zHat.cap +
    ∑ k : P.parts, (k.1.card : ℝ) *
      ((∑ g : G, inst.opCost g * zHat.power g k * inst.delta) + inst.nsCost * zHat.unserved k)

lemma aggObj_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    aggObj inst P zHat = invCostTerm inst zHat.cap +
      ∑ k : P.parts, (k.1.card : ℝ) *
        ((∑ g : G, inst.opCost g * zHat.power g k * inst.delta) + inst.nsCost * zHat.unserved k) :=
  rfl

@[simp, grind =] lemma aggObj_apply [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    aggObj inst P zHat = invCostTerm inst zHat.cap +
      ∑ k : P.parts, (k.1.card : ℝ) *
        ((∑ g : G, inst.opCost g * zHat.power g k * inst.delta) + inst.nsCost * zHat.unserved k) :=
  rfl

/-- Feasibility of `\hat{z}` in the aggregated MILP model (Equations `(5a)`–`(5c)` and
`\hat{b}_g ∈ {0, 1}`). -/
def IsAggFeasible [Fintype G] (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) : Prop :=
  (∀ k : P.parts, (∑ g : G, zHat.power g k * inst.delta) + zHat.unserved k = aggDemand inst k.1) ∧
    (∀ g : G, ∀ k : P.parts,
      0 ≤ zHat.power g k ∧ zHat.power g k ≤ zHat.cap g * aggCapFactor inst g k.1) ∧
    IsInvFeasible inst (FirstStageInv.ofSchedule zHat)

lemma isAggFeasible_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    IsAggFeasible inst P zHat =
      ((∀ k : P.parts,
          (∑ g : G, zHat.power g k * inst.delta) + zHat.unserved k = aggDemand inst k.1) ∧
        (∀ g : G, ∀ k : P.parts,
          0 ≤ zHat.power g k ∧ zHat.power g k ≤ zHat.cap g * aggCapFactor inst g k.1) ∧
        IsInvFeasible inst (FirstStageInv.ofSchedule zHat)) := rfl

@[simp, grind =] lemma isAggFeasible_iff [Fintype G] {inst : VppInstance G T}
    {P : Finpartition (Finset.univ : Finset T)} {zHat : VppSchedule G P.parts} :
    IsAggFeasible inst P zHat ↔
      (∀ k : P.parts,
          (∑ g : G, zHat.power g k * inst.delta) + zHat.unserved k = aggDemand inst k.1) ∧
        (∀ g : G, ∀ k : P.parts,
          0 ≤ zHat.power g k ∧ zHat.power g k ≤ zHat.cap g * aggCapFactor inst g k.1) ∧
        IsInvFeasible inst (FirstStageInv.ofSchedule zHat) := Iff.rfl

/-- Feasible set of the aggregated MILP model `(5)`. -/
def aggFeasibleSet [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : Set (VppSchedule G P.parts) :=
  {zHat | IsAggFeasible inst P zHat}

lemma aggFeasibleSet_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggFeasibleSet inst P = {zHat | IsAggFeasible inst P zHat} := rfl

@[simp, grind =] lemma mem_aggFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {P : Finpartition (Finset.univ : Finset T)} {zHat : VppSchedule G P.parts} :
    zHat ∈ aggFeasibleSet inst P ↔ IsAggFeasible inst P zHat := Iff.rfl

/-- Optimal objective value `\hat{J}^*` of the aggregated MILP model `(5)`. -/
noncomputable def aggOptVal [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : ℝ :=
  sInf (aggObj inst P '' aggFeasibleSet inst P)

lemma aggOptVal_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggOptVal inst P = sInf (aggObj inst P '' aggFeasibleSet inst P) := rfl

@[simp, grind =] lemma aggOptVal_apply [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggOptVal inst P = sInf (aggObj inst P '' aggFeasibleSet inst P) := rfl

/-- Zero-investment, zero-dispatch schedule for the aggregated MILP model `(5)`. -/
noncomputable def aggZeroDispatch (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : VppSchedule G P.parts :=
  ⟨0, 0, 0, fun k ↦ aggDemand inst k.1⟩

lemma aggZeroDispatch_def (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggZeroDispatch inst P = ⟨0, 0, 0, fun k ↦ aggDemand inst k.1⟩ := rfl

@[simp, grind =] lemma aggZeroDispatch_cap (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : (aggZeroDispatch inst P).cap = 0 := rfl

@[simp, grind =] lemma aggZeroDispatch_built (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : (aggZeroDispatch inst P).built = 0 := rfl

@[simp, grind =] lemma aggZeroDispatch_power (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : (aggZeroDispatch inst P).power = 0 := rfl

@[simp, grind =] lemma aggZeroDispatch_unserved (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (k : P.parts) :
    (aggZeroDispatch inst P).unserved k = aggDemand inst k.1 := rfl

/-- Aggregated feasibility strengthened with nonnegativity `0 ≤ \hat{d}^{ns}_k`. -/
def IsAggNonnegNsFeasible [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) : Prop :=
  IsAggFeasible inst P zHat ∧ ∀ k : P.parts, 0 ≤ zHat.unserved k

lemma isAggNonnegNsFeasible_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    IsAggNonnegNsFeasible inst P zHat =
      (IsAggFeasible inst P zHat ∧ ∀ k : P.parts, 0 ≤ zHat.unserved k) := rfl

@[simp, grind =] lemma isAggNonnegNsFeasible_iff [Fintype G] {inst : VppInstance G T}
    {P : Finpartition (Finset.univ : Finset T)} {zHat : VppSchedule G P.parts} :
    IsAggNonnegNsFeasible inst P zHat ↔
      IsAggFeasible inst P zHat ∧ ∀ k : P.parts, 0 ≤ zHat.unserved k := Iff.rfl

/-- Feasible set of the aggregated MILP with `0 ≤ \hat{d}^{ns}_k`. -/
def aggNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : Set (VppSchedule G P.parts) :=
  {zHat | IsAggNonnegNsFeasible inst P zHat}

lemma aggNonnegNsFeasibleSet_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggNonnegNsFeasibleSet inst P = {zHat | IsAggNonnegNsFeasible inst P zHat} := rfl

@[simp, grind =] lemma mem_aggNonnegNsFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {P : Finpartition (Finset.univ : Finset T)} {zHat : VppSchedule G P.parts} :
    zHat ∈ aggNonnegNsFeasibleSet inst P ↔ IsAggNonnegNsFeasible inst P zHat := Iff.rfl

/-- Optimal objective value of the aggregated MILP with `0 ≤ \hat{d}^{ns}_k`. -/
noncomputable def aggNonnegNsOptVal [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) : ℝ :=
  sInf (aggObj inst P '' aggNonnegNsFeasibleSet inst P)

lemma aggNonnegNsOptVal_def [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggNonnegNsOptVal inst P = sInf (aggObj inst P '' aggNonnegNsFeasibleSet inst P) := rfl

@[simp, grind =] lemma aggNonnegNsOptVal_apply [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggNonnegNsOptVal inst P = sInf (aggObj inst P '' aggNonnegNsFeasibleSet inst P) := rfl

/-- Packages the aggregated VPP model `(4)`–`(5)` as a canonical
`Optimization.MixedBinaryProgram` with binary variables `\hat{b} : G → ℝ`. -/
def toAggProgram [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    Optimization.MixedBinaryProgram G ((G → ℝ) × (G → P.parts → ℝ) × (P.parts → ℝ)) where
  obj b cont := aggObj inst P ⟨cont.1, b, cont.2.1, cont.2.2⟩
  constraintSet := {w |
    (∀ k : P.parts,
      (∑ g : G, w.2.2.1 g k * inst.delta) + w.2.2.2 k = aggDemand inst k.1) ∧
    (∀ g : G, ∀ k : P.parts,
      0 ≤ w.2.2.1 g k ∧ w.2.2.1 g k ≤ w.2.1 g * aggCapFactor inst g k.1) ∧
    (∀ g : G, w.1 g * inst.capMin g ≤ w.2.1 g ∧ w.2.1 g ≤ w.1 g * inst.capMax g)}

@[simp, grind =] lemma obj_toAggProgram [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    (toAggProgram inst P).obj zHat.built (zHat.cap, zHat.power, zHat.unserved) =
      aggObj inst P zHat := rfl

lemma isMIPFeasible_toAggProgram_iff [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    (toAggProgram inst P).IsMIPFeasible zHat.built (zHat.cap, zHat.power, zHat.unserved) ↔
      IsAggFeasible inst P zHat := by
  simp only [Optimization.MixedBinaryProgram.isMIPFeasible_iff,
    Optimization.MixedBinaryProgram.constraints_iff, toAggProgram, Set.mem_ofPred_eq,
    isAggFeasible_iff, isInvFeasible_iff, FirstStageInv.ofSchedule_cap,
    FirstStageInv.ofSchedule_built]
  tauto

end WithPartition

end AggregatedModel

/-! ### 4. Operational optimization model (fixed first-stage investments) -/

section OperationalModel

variable {G T : Type*}

/-- Single-period operational objective `\sum_{g ∈ G} C^{op}_g p_g Δ + C^{ns} d^{ns}`. -/
def periodOpObj [Fintype G] (inst : VppInstance G T) (d : PeriodDispatch G) : ℝ :=
  (∑ g : G, inst.opCost g * d.power g * inst.delta) + inst.nsCost * d.unserved

lemma periodOpObj_def [Fintype G] (inst : VppInstance G T) (d : PeriodDispatch G) :
    periodOpObj inst d =
      (∑ g : G, inst.opCost g * d.power g * inst.delta) + inst.nsCost * d.unserved := rfl

@[simp, grind =] lemma periodOpObj_apply [Fintype G] (inst : VppInstance G T)
    (d : PeriodDispatch G) :
    periodOpObj inst d =
      (∑ g : G, inst.opCost g * d.power g * inst.delta) + inst.nsCost * d.unserved := rfl

/-- Single-period operational feasibility at time period `t` for fixed first-stage capacity
`inv.cap`. -/
def IsPeriodOpFeasible [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) (d : PeriodDispatch G) : Prop :=
  (∑ g : G, d.power g * inst.delta) + d.unserved = inst.demand t ∧
    ∀ g : G, 0 ≤ d.power g ∧ d.power g ≤ inst.capFactor g t * inv.cap g

lemma isPeriodOpFeasible_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) (d : PeriodDispatch G) :
    IsPeriodOpFeasible inst inv t d =
      ((∑ g : G, d.power g * inst.delta) + d.unserved = inst.demand t ∧
        ∀ g : G, 0 ≤ d.power g ∧ d.power g ≤ inst.capFactor g t * inv.cap g) := rfl

@[simp, grind =] lemma isPeriodOpFeasible_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {t : T} {d : PeriodDispatch G} :
    IsPeriodOpFeasible inst inv t d ↔
      (∑ g : G, d.power g * inst.delta) + d.unserved = inst.demand t ∧
        ∀ g : G, 0 ≤ d.power g ∧ d.power g ≤ inst.capFactor g t * inv.cap g := Iff.rfl

/-- Feasible set for the period-`t` operational subproblem. -/
def periodOpFeasibleSet [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) : Set (PeriodDispatch G) :=
  {d | IsPeriodOpFeasible inst inv t d}

lemma periodOpFeasibleSet_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) : periodOpFeasibleSet inst inv t = {d | IsPeriodOpFeasible inst inv t d} := rfl

@[simp, grind =] lemma mem_periodOpFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {t : T} {d : PeriodDispatch G} :
    d ∈ periodOpFeasibleSet inst inv t ↔ IsPeriodOpFeasible inst inv t d := Iff.rfl

/-- Optimal operational cost for period `t` given fixed first-stage investments `inv`. -/
noncomputable def periodOpOptVal [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) : ℝ :=
  sInf (periodOpObj inst '' periodOpFeasibleSet inst inv t)

lemma periodOpOptVal_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) (t : T) :
    periodOpOptVal inst inv t = sInf (periodOpObj inst '' periodOpFeasibleSet inst inv t) := rfl

@[simp, grind =] lemma periodOpOptVal_apply [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) :
    periodOpOptVal inst inv t = sInf (periodOpObj inst '' periodOpFeasibleSet inst inv t) := rfl

/-- Horizon-wide operational feasibility of `disp : T → PeriodDispatch G` for fixed `inv`. -/
def IsOpFeasible [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) : Prop :=
  ∀ t : T, IsPeriodOpFeasible inst inv t (disp t)

lemma isOpFeasible_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) :
    IsOpFeasible inst inv disp = (∀ t : T, IsPeriodOpFeasible inst inv t (disp t)) := rfl

@[simp, grind =] lemma isOpFeasible_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {disp : T → PeriodDispatch G} :
    IsOpFeasible inst inv disp ↔ ∀ t : T, IsPeriodOpFeasible inst inv t (disp t) := Iff.rfl

/-- Total cost of fixed first-stage investment `inv` plus second-stage dispatch `disp`. -/
def opObj [Fintype G] [Fintype T] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) : ℝ :=
  invCostTerm inst inv.cap + ∑ t : T, periodOpObj inst (disp t)

lemma opObj_def [Fintype G] [Fintype T] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) :
    opObj inst inv disp = invCostTerm inst inv.cap + ∑ t : T, periodOpObj inst (disp t) := rfl

@[simp, grind =] lemma opObj_apply [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (disp : T → PeriodDispatch G) :
    opObj inst inv disp = invCostTerm inst inv.cap + ∑ t : T, periodOpObj inst (disp t) := rfl

/-- Feasible dispatch set across all time periods for fixed first-stage investments `inv`. -/
def opFeasibleSet [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    Set (T → PeriodDispatch G) :=
  {disp | IsOpFeasible inst inv disp}

lemma opFeasibleSet_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    opFeasibleSet inst inv = {disp | IsOpFeasible inst inv disp} := rfl

@[simp, grind =] lemma mem_opFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {disp : T → PeriodDispatch G} :
    disp ∈ opFeasibleSet inst inv ↔ IsOpFeasible inst inv disp := Iff.rfl

/-- Optimal objective value of the operational problem given fixed first-stage investments `inv`. -/
noncomputable def opOptVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) : ℝ :=
  sInf (opObj inst inv '' opFeasibleSet inst inv)

lemma opOptVal_def [Fintype G] [Fintype T] (inst : VppInstance G T) (inv : FirstStageInv G) :
    opOptVal inst inv = sInf (opObj inst inv '' opFeasibleSet inst inv) := rfl

@[simp, grind =] lemma opOptVal_apply [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    opOptVal inst inv = sInf (opObj inst inv '' opFeasibleSet inst inv) := rfl

/-- Single-period operational feasibility strengthened with `0 ≤ d.unserved`. -/
def IsPeriodOpNonnegNsFeasible [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) (d : PeriodDispatch G) : Prop :=
  IsPeriodOpFeasible inst inv t d ∧ 0 ≤ d.unserved

lemma isPeriodOpNonnegNsFeasible_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) (d : PeriodDispatch G) :
    IsPeriodOpNonnegNsFeasible inst inv t d =
      (IsPeriodOpFeasible inst inv t d ∧ 0 ≤ d.unserved) := rfl

@[simp, grind =] lemma isPeriodOpNonnegNsFeasible_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {t : T} {d : PeriodDispatch G} :
    IsPeriodOpNonnegNsFeasible inst inv t d ↔
      IsPeriodOpFeasible inst inv t d ∧ 0 ≤ d.unserved := Iff.rfl

/-- Feasible set for the period-`t` operational subproblem with `0 ≤ d^{ns}_t`. -/
def periodOpNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) : Set (PeriodDispatch G) :=
  {d | IsPeriodOpNonnegNsFeasible inst inv t d}

lemma periodOpNonnegNsFeasibleSet_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) :
    periodOpNonnegNsFeasibleSet inst inv t = {d | IsPeriodOpNonnegNsFeasible inst inv t d} := rfl

@[simp, grind =] lemma mem_periodOpNonnegNsFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {t : T} {d : PeriodDispatch G} :
    d ∈ periodOpNonnegNsFeasibleSet inst inv t ↔ IsPeriodOpNonnegNsFeasible inst inv t d :=
  Iff.rfl

/-- Optimal period-`t` operational cost with `0 ≤ d^{ns}_t`. -/
noncomputable def periodOpNonnegNsOptVal [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) : ℝ :=
  sInf (periodOpObj inst '' periodOpNonnegNsFeasibleSet inst inv t)

lemma periodOpNonnegNsOptVal_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (t : T) :
    periodOpNonnegNsOptVal inst inv t =
      sInf (periodOpObj inst '' periodOpNonnegNsFeasibleSet inst inv t) := rfl

@[simp, grind =] lemma periodOpNonnegNsOptVal_apply [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) :
    periodOpNonnegNsOptVal inst inv t =
      sInf (periodOpObj inst '' periodOpNonnegNsFeasibleSet inst inv t) := rfl

/-- Horizon-wide operational feasibility strengthened with `0 ≤ d^{ns}_t`. -/
def IsOpNonnegNsFeasible [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) : Prop :=
  ∀ t : T, IsPeriodOpNonnegNsFeasible inst inv t (disp t)

lemma isOpNonnegNsFeasible_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G)
    (disp : T → PeriodDispatch G) :
    IsOpNonnegNsFeasible inst inv disp =
      (∀ t : T, IsPeriodOpNonnegNsFeasible inst inv t (disp t)) := rfl

@[simp, grind =] lemma isOpNonnegNsFeasible_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {disp : T → PeriodDispatch G} :
    IsOpNonnegNsFeasible inst inv disp ↔
      ∀ t : T, IsPeriodOpNonnegNsFeasible inst inv t (disp t) := Iff.rfl

/-- Feasible set for the horizon-wide operational problem with `0 ≤ d^{ns}_t`. -/
def opNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    Set (T → PeriodDispatch G) :=
  {disp | IsOpNonnegNsFeasible inst inv disp}

lemma opNonnegNsFeasibleSet_def [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    opNonnegNsFeasibleSet inst inv = {disp | IsOpNonnegNsFeasible inst inv disp} := rfl

@[simp, grind =] lemma mem_opNonnegNsFeasibleSet_iff [Fintype G] {inst : VppInstance G T}
    {inv : FirstStageInv G} {disp : T → PeriodDispatch G} :
    disp ∈ opNonnegNsFeasibleSet inst inv ↔ IsOpNonnegNsFeasible inst inv disp := Iff.rfl

/-- Optimal operational objective value with `0 ≤ d^{ns}_t`. -/
noncomputable def opNonnegNsOptVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) : ℝ :=
  sInf (opObj inst inv '' opNonnegNsFeasibleSet inst inv)

lemma opNonnegNsOptVal_def [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    opNonnegNsOptVal inst inv = sInf (opObj inst inv '' opNonnegNsFeasibleSet inst inv) := rfl

@[simp, grind =] lemma opNonnegNsOptVal_apply [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    opNonnegNsOptVal inst inv = sInf (opObj inst inv '' opNonnegNsFeasibleSet inst inv) := rfl

end OperationalModel

/-! ### 5. Iterative TSA algorithm state machine -/

section AlgorithmDefs

/-- Hyperparameters of Algorithm 1: initial clusters `K^0`, step size `α`, optimality threshold
`\epsilon^{thr}`, and maximum iteration count `\overline{I}`. -/
@[ext]
structure TsaParams where
  /-- Initial number of representative clusters `K^0`. -/
  initClusters : ℕ
  /-- Adaptive cluster-increment step size `α`. -/
  alpha : ℕ
  /-- Relative optimality gap tolerance `\epsilon^{thr}`. -/
  epsThr : ℝ
  /-- Maximum iteration index `\overline{I}` before termination. -/
  maxIter : ℕ

/-- State at the start of an iteration of Algorithm 1: iteration counter `i`, cluster target
`K^i`, running bounds `J^{LB}`, `J^{UB}`, and current optimality gap `\epsilon^i` (with `+∞ = ⊤`
at initialization). -/
@[ext]
structure TsaState where
  /-- Iteration counter `i`. -/
  iter : ℕ
  /-- Cluster budget `K^i`. -/
  clusters : ℕ
  /-- Current lower bound `J^{LB, i}`. -/
  lb : ℝ
  /-- Current upper bound `J^{UB, i}`. -/
  ub : ℝ
  /-- Current relative optimality gap `\epsilon^i ∈ ℝ ∪ {+∞}`. -/
  gap : WithTop ℝ

/-- Initialization of Algorithm 1: `i := 0`, `K^0`, and `\epsilon^0 := +∞`. -/
def initTsaState (params : TsaParams) : TsaState :=
  ⟨0, params.initClusters, 0, 0, ⊤⟩

lemma initTsaState_def (params : TsaParams) :
    initTsaState params = ⟨0, params.initClusters, 0, 0, ⊤⟩ := rfl

@[simp, grind =] lemma initTsaState_iter (params : TsaParams) :
    (initTsaState params).iter = 0 := rfl

@[simp, grind =] lemma initTsaState_clusters (params : TsaParams) :
    (initTsaState params).clusters = params.initClusters := rfl

@[simp, grind =] lemma initTsaState_lb (params : TsaParams) : (initTsaState params).lb = 0 := rfl

@[simp, grind =] lemma initTsaState_ub (params : TsaParams) : (initTsaState params).ub = 0 := rfl

@[simp, grind =] lemma initTsaState_gap (params : TsaParams) :
    (initTsaState params).gap = ⊤ := rfl

/-- Loop guard `\epsilon^i > \epsilon^{thr} ∧ i ≤ \overline{I}` of Algorithm 1. -/
def tsaLoopCond (params : TsaParams) (s : TsaState) : Prop :=
  (params.epsThr : WithTop ℝ) < s.gap ∧ s.iter ≤ params.maxIter

lemma tsaLoopCond_def (params : TsaParams) (s : TsaState) :
    tsaLoopCond params s = ((params.epsThr : WithTop ℝ) < s.gap ∧ s.iter ≤ params.maxIter) := rfl

@[simp, grind =] lemma tsaLoopCond_iff {params : TsaParams} {s : TsaState} :
    tsaLoopCond params s ↔ (params.epsThr : WithTop ℝ) < s.gap ∧ s.iter ≤ params.maxIter := Iff.rfl

/-- Relative optimality gap `(J^{UB} - J^{LB}) / J^{UB}` (Equation `(7)`), reusing
`Optimization.relativeOptimalityGap`. -/
noncomputable def tsaRelGap (ub lb : ℝ) : ℝ :=
  Optimization.relativeOptimalityGap ub lb

lemma tsaRelGap_def (ub lb : ℝ) : tsaRelGap ub lb = Optimization.relativeOptimalityGap ub lb := rfl

@[simp, grind =] lemma tsaRelGap_apply (ub lb : ℝ) :
    tsaRelGap ub lb = (ub - lb) / ub := rfl

/-- Adaptive cluster-count update `K^{i+1} := K^i + α * ⌊\epsilon^{i+1}⌋` clamped at zero in `ℕ`. -/
noncomputable def clusterCountUpdate (clusters alpha : ℕ) (gapVal : ℝ) : ℕ :=
  Int.toNat ((clusters : ℤ) + (alpha : ℤ) * ⌊gapVal⌋)

lemma clusterCountUpdate_def (clusters alpha : ℕ) (gapVal : ℝ) :
    clusterCountUpdate clusters alpha gapVal =
      Int.toNat ((clusters : ℤ) + (alpha : ℤ) * ⌊gapVal⌋) := rfl

@[simp, grind =] lemma clusterCountUpdate_apply (clusters alpha : ℕ) (gapVal : ℝ) :
    clusterCountUpdate clusters alpha gapVal =
      Int.toNat ((clusters : ℤ) + (alpha : ℤ) * ⌊gapVal⌋) := rfl

/-- Single iteration transition `s ↦ s'` of Algorithm 1 given clustering `P`, solving the
aggregated MILP `(5)` and the parallel per-period operational optimization subproblems. -/
def IsTsaStep {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) (P : Finpartition (Finset.univ : Finset T))
    (s s' : TsaState) : Prop :=
  ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
    zHat ∈ aggFeasibleSet inst P ∧
    IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zHat ∧
    (∀ t : T, disp t ∈ periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
      IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t)
        (disp t)) ∧
    let tildeLB := aggObj inst P zHat
    let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
    let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
    let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
    let eps' := tsaRelGap ub' lb'
    s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps', lb', ub', (eps' : WithTop ℝ)⟩

lemma isTsaStep_def {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) (P : Finpartition (Finset.univ : Finset T))
    (s s' : TsaState) :
    IsTsaStep inst params P s s' =
      (∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
        zHat ∈ aggFeasibleSet inst P ∧
        IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zHat ∧
        (∀ t : T, disp t ∈ periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
          IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t)
            (disp t)) ∧
        let tildeLB := aggObj inst P zHat
        let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
        let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
        let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
        let eps' := tsaRelGap ub' lb'
        s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps',
          lb', ub', (eps' : WithTop ℝ)⟩) := rfl

lemma isTsaStep_iff {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    {inst : VppInstance G T} {params : TsaParams} {P : Finpartition (Finset.univ : Finset T)}
    {s s' : TsaState} :
    IsTsaStep inst params P s s' ↔
      ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
        zHat ∈ aggFeasibleSet inst P ∧
        IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zHat ∧
        (∀ t : T, disp t ∈ periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
          IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t)
            (disp t)) ∧
        let tildeLB := aggObj inst P zHat
        let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
        let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
        let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
        let eps' := tsaRelGap ub' lb'
        s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps',
          lb', ub', (eps' : WithTop ℝ)⟩ := Iff.rfl

/-- Finite execution trace of `n` loop steps of Algorithm 1 starting from `initTsaState params`. -/
def IsTsaRun {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) {n : ℕ}
    (parts : Fin n → Finpartition (Finset.univ : Finset T))
    (states : Fin (n + 1) → TsaState) : Prop :=
  states 0 = initTsaState params ∧
    ∀ k : Fin n,
      tsaLoopCond params (states k.castSucc) ∧
      IsTsaStep inst params (parts k) (states k.castSucc) (states k.succ)

lemma isTsaRun_def {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) {n : ℕ}
    (parts : Fin n → Finpartition (Finset.univ : Finset T))
    (states : Fin (n + 1) → TsaState) :
    IsTsaRun inst params parts states = (states 0 = initTsaState params ∧
      ∀ k : Fin n,
        tsaLoopCond params (states k.castSucc) ∧
        IsTsaStep inst params (parts k) (states k.castSucc) (states k.succ)) := rfl

@[simp, grind =] lemma isTsaRun_iff {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState} :
    IsTsaRun inst params parts states ↔ (states 0 = initTsaState params ∧
      ∀ k : Fin n,
        tsaLoopCond params (states k.castSucc) ∧
        IsTsaStep inst params (parts k) (states k.castSucc) (states k.succ)) := Iff.rfl

/-- Single iteration transition of Algorithm 1 with `0 ≤ d^{ns}` enforced on both the aggregated
and operational subproblems. -/
def IsTsaNonnegNsStep {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) (P : Finpartition (Finset.univ : Finset T))
    (s s' : TsaState) : Prop :=
  ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
    zHat ∈ aggNonnegNsFeasibleSet inst P ∧
    IsMinOn (aggObj inst P) (aggNonnegNsFeasibleSet inst P) zHat ∧
    (∀ t : T, disp t ∈ periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
      IsMinOn (periodOpObj inst)
        (periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t) (disp t)) ∧
    let tildeLB := aggObj inst P zHat
    let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
    let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
    let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
    let eps' := tsaRelGap ub' lb'
    s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps', lb', ub', (eps' : WithTop ℝ)⟩

lemma isTsaNonnegNsStep_def {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) (P : Finpartition (Finset.univ : Finset T))
    (s s' : TsaState) :
    IsTsaNonnegNsStep inst params P s s' =
      (∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
        zHat ∈ aggNonnegNsFeasibleSet inst P ∧
        IsMinOn (aggObj inst P) (aggNonnegNsFeasibleSet inst P) zHat ∧
        (∀ t : T, disp t ∈ periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
          IsMinOn (periodOpObj inst)
            (periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t) (disp t)) ∧
        let tildeLB := aggObj inst P zHat
        let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
        let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
        let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
        let eps' := tsaRelGap ub' lb'
        s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps',
          lb', ub', (eps' : WithTop ℝ)⟩) := rfl

lemma isTsaNonnegNsStep_iff {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    {inst : VppInstance G T} {params : TsaParams} {P : Finpartition (Finset.univ : Finset T)}
    {s s' : TsaState} :
    IsTsaNonnegNsStep inst params P s s' ↔
      ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
        zHat ∈ aggNonnegNsFeasibleSet inst P ∧
        IsMinOn (aggObj inst P) (aggNonnegNsFeasibleSet inst P) zHat ∧
        (∀ t : T, disp t ∈ periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t ∧
          IsMinOn (periodOpObj inst)
            (periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t) (disp t)) ∧
        let tildeLB := aggObj inst P zHat
        let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
        let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
        let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
        let eps' := tsaRelGap ub' lb'
        s' = ⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps',
          lb', ub', (eps' : WithTop ℝ)⟩ := Iff.rfl

/-- Finite execution trace of `n` loop steps of Algorithm 1 with `0 ≤ d^{ns}`. -/
def IsTsaNonnegNsRun {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) {n : ℕ}
    (parts : Fin n → Finpartition (Finset.univ : Finset T))
    (states : Fin (n + 1) → TsaState) : Prop :=
  states 0 = initTsaState params ∧
    ∀ k : Fin n,
      tsaLoopCond params (states k.castSucc) ∧
      IsTsaNonnegNsStep inst params (parts k) (states k.castSucc) (states k.succ)

lemma isTsaNonnegNsRun_def {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (params : TsaParams) {n : ℕ}
    (parts : Fin n → Finpartition (Finset.univ : Finset T))
    (states : Fin (n + 1) → TsaState) :
    IsTsaNonnegNsRun inst params parts states = (states 0 = initTsaState params ∧
      ∀ k : Fin n,
        tsaLoopCond params (states k.castSucc) ∧
        IsTsaNonnegNsStep inst params (parts k) (states k.castSucc) (states k.succ)) := rfl

@[simp, grind =] lemma isTsaNonnegNsRun_iff {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]
    {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState} :
    IsTsaNonnegNsRun inst params parts states ↔ (states 0 = initTsaState params ∧
      ∀ k : Fin n,
        tsaLoopCond params (states k.castSucc) ∧
        IsTsaNonnegNsStep inst params (parts k) (states k.castSucc) (states k.succ)) := Iff.rfl

end AlgorithmDefs

end VppPlanning
