module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# AC-OPF Network Parameters, State Space, and Constraint Predicates

This module defines the electric power network constants (`PowerGrid`), lifted rectangular
decision vector (`ACState`), real topological vector space structure (`ACState.coordEquiv`,
`ACState.linearEquiv`, `ACState.homeomorph`), nodal power aggregations (`nodalGenActive`,
`nodalGenReactive`, `nodalBranchActiveOut`, `nodalBranchReactiveOut`) with fiberwise
conservation identities, and all AC-OPF objective, linear-conic operational core, and exact
quadratic voltage lifting predicates under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.05623».PowerGrid`, `Papers.«arxiv-2501.05623».ACState`,
  `Papers.«arxiv-2501.05623».ACStateCoord`, `Papers.«arxiv-2501.05623».ACState.coordEquiv`,
  `Papers.«arxiv-2501.05623».ACState.linearEquiv`, `Papers.«arxiv-2501.05623».ACState.homeomorph`.
- `Papers.«arxiv-2501.05623».nodalGenActive`, `Papers.«arxiv-2501.05623».nodalGenReactive`,
  `Papers.«arxiv-2501.05623».nodalBranchActiveOut`,
  `Papers.«arxiv-2501.05623».nodalBranchReactiveOut`.
- `Papers.«arxiv-2501.05623».acObjective`, `Papers.«arxiv-2501.05623».IsActivePowerBalance`,
  `Papers.«arxiv-2501.05623».IsReactivePowerBalance`,
  `Papers.«arxiv-2501.05623».IsBranchPowerFlow`, `Papers.«arxiv-2501.05623».IsThermalBounded`,
  `Papers.«arxiv-2501.05623».IsVoltageMagBounded`, `Papers.«arxiv-2501.05623».IsActiveGenBounded`,
  `Papers.«arxiv-2501.05623».IsReactiveGenBounded`,
  `Papers.«arxiv-2501.05623».IsBranchOperationalCore`,
  `Papers.«arxiv-2501.05623».IsActiveOperationalCore`,
  `Papers.«arxiv-2501.05623».IsReactiveOperationalCore`,
  `Papers.«arxiv-2501.05623».IsLinearConicCore`, `Papers.«arxiv-2501.05623».IsExactVoltageLift`,
  `Papers.«arxiv-2501.05623».stateOfVoltages`, `Papers.«arxiv-2501.05623».IsACFeasible`,
  `Papers.«arxiv-2501.05623».acFeasibleSet`, `Papers.«arxiv-2501.05623».IsACOptimal`.

## Source correspondence

Formalizes the Nomenclature table (lines 86–131) and Section II.A (`\label{eq:1}`,
`\label{eq:1a}`–`\label{eq:1n}`, lines 159–185) of `main.tex`:
- Nomenclature sets, constants, variables, and cost functions (lines 89–131, 182): `PowerGrid`,
  `ACState`.
- Objective `\label{eq:1a}`: `acObjective`, `IsACOptimal`.
- Nodal active and reactive power balance `\label{eq:1b}`–`\label{eq:1c}`: `nodalGenActive`,
  `nodalGenReactive`, `nodalBranchActiveOut`, `nodalBranchReactiveOut`, `IsActivePowerBalance`,
  `IsReactivePowerBalance`.
- Branch power flow equations `\label{eq:1d}`–`\label{eq:1g}`: `branchActiveFromVal`,
  `branchActiveToVal`, `branchReactiveFromVal`, `branchReactiveToVal`, `IsBranchActiveFrom`,
  `IsBranchActiveTo`, `IsBranchReactiveFrom`, `IsBranchReactiveTo`, `IsBranchPowerFlow`.
- Thermal and operational bounds `\label{eq:1h}`–`\label{eq:1k}`: `IsThermalBounded`,
  `isThermalBounded_iff_mem_secondOrderCone`, `IsVoltageMagBounded`, `IsActiveGenBounded`,
  `IsReactiveGenBounded`.
- Linear-conic operational core `\label{eq:1b}`–`\label{eq:1k}` and exact voltage lifting
  `\label{eq:1l}`–`\label{eq:1n}` (line 184): `IsLinearConicCore`, `linearConicCoreSet`,
  `IsDiagVoltageLift`, `IsCosVoltageLift`, `IsSinVoltageLift`, `IsExactVoltageLift`,
  `stateOfVoltages`, `IsACFeasible`, `acFeasibleSet`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### Electric power network parameters and lifted rectangular decision space -/

/-- Electric power network constants over bus index type `N`, generator index type `G`, and
directed branch index type `E`. -/
@[ext] structure PowerGrid (N G E : Type*) where
  /-- Bus hosting generating unit `k`. -/
  genBus : G → N
  /-- Sending (from) bus of directed branch `e`. -/
  busFrom : E → N
  /-- Receiving (to) bus of directed branch `e`. -/
  busTo : E → N
  /-- Nodal shunt conductance at bus `i`. -/
  gSh : N → ℝ
  /-- Nodal shunt susceptance at bus `i`. -/
  bSh : N → ℝ
  /-- Active power demand at bus `i`. -/
  pDemand : N → ℝ
  /-- Reactive power demand at bus `i`. -/
  qDemand : N → ℝ
  /-- Minimum voltage magnitude bound at bus `i`. -/
  vMin : N → ℝ
  /-- Maximum voltage magnitude bound at bus `i`. -/
  vMax : N → ℝ
  /-- Series conductance of branch `e`. -/
  gSeries : E → ℝ
  /-- Series susceptance of branch `e`. -/
  bSeries : E → ℝ
  /-- Line charging shunt susceptance at each end of branch `e`. -/
  bLineSh : E → ℝ
  /-- Off-nominal transformer tap ratio of branch `e`. -/
  tap : E → ℝ
  /-- Apparent power thermal limit of branch `e`. -/
  sMax : E → ℝ
  /-- Minimum active power generation limit of unit `k`. -/
  pMin : G → ℝ
  /-- Maximum active power generation limit of unit `k`. -/
  pMax : G → ℝ
  /-- Minimum reactive power generation limit of unit `k`. -/
  qMin : G → ℝ
  /-- Maximum reactive power generation limit of unit `k`. -/
  qMax : G → ℝ
  /-- Production cost function of generating unit `k`. -/
  genCost : G → ℝ → ℝ

/-- Decision variable vector `Ξ` for the lifted rectangular AC optimal power flow problem. -/
@[ext] structure ACState (N G E : Type*) where
  /-- Active power output of generating unit `k`. -/
  pGen : G → ℝ
  /-- Reactive power output of generating unit `k`. -/
  qGen : G → ℝ
  /-- Active power flow entering branch `e` at `busFrom e`. -/
  pFr : E → ℝ
  /-- Reactive power flow entering branch `e` at `busFrom e`. -/
  qFr : E → ℝ
  /-- Active power flow entering branch `e` at `busTo e`. -/
  pTo : E → ℝ
  /-- Reactive power flow entering branch `e` at `busTo e`. -/
  qTo : E → ℝ
  /-- Lifted squared voltage magnitude variable at bus `i`. -/
  cDiag : N → ℝ
  /-- Lifted real inner-product voltage variable on branch `e`. -/
  cBranch : E → ℝ
  /-- Lifted cross-product voltage variable on branch `e`. -/
  sBranch : E → ℝ
  /-- Rectangular real voltage component at bus `i`. -/
  vRe : N → ℝ
  /-- Rectangular imaginary voltage component at bus `i`. -/
  vIm : N → ℝ

/-- Ambient eleven-fold product of real function spaces canonically isomorphic to
`ACState N G E`. -/
abbrev ACStateCoord (N G E : Type*) : Type _ :=
  (G → ℝ) × (G → ℝ) × (E → ℝ) × (E → ℝ) × (E → ℝ) × (E → ℝ) ×
    (N → ℝ) × (E → ℝ) × (E → ℝ) × (N → ℝ) × (N → ℝ)

namespace ACState

section AlgebraAndTopology

variable {N G E : Type*}

/-- Canonical bijection between `ACState N G E` and `ACStateCoord N G E`. -/
def coordEquiv (N G E : Type*) : ACState N G E ≃ ACStateCoord N G E where
  toFun x := (x.pGen, x.qGen, x.pFr, x.qFr, x.pTo, x.qTo,
    x.cDiag, x.cBranch, x.sBranch, x.vRe, x.vIm)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
    y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.1,
    y.2.2.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma coordEquiv_apply (x : ACState N G E) :
    coordEquiv N G E x = (x.pGen, x.qGen, x.pFr, x.qFr, x.pTo, x.qTo,
      x.cDiag, x.cBranch, x.sBranch, x.vRe, x.vIm) := rfl
@[simp, grind =] lemma coordEquiv_symm_apply (y : ACStateCoord N G E) :
    (coordEquiv N G E).symm y = ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
      y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.1,
      y.2.2.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.2.2⟩ := rfl

instance : Zero (ACState N G E) where zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
instance : Inhabited (ACState N G E) := ⟨0⟩
instance : Add (ACState N G E) where
  add x y := ⟨x.pGen + y.pGen, x.qGen + y.qGen, x.pFr + y.pFr, x.qFr + y.qFr,
    x.pTo + y.pTo, x.qTo + y.qTo, x.cDiag + y.cDiag, x.cBranch + y.cBranch,
    x.sBranch + y.sBranch, x.vRe + y.vRe, x.vIm + y.vIm⟩
instance : Neg (ACState N G E) where
  neg x := ⟨-x.pGen, -x.qGen, -x.pFr, -x.qFr, -x.pTo, -x.qTo,
    -x.cDiag, -x.cBranch, -x.sBranch, -x.vRe, -x.vIm⟩
instance : Sub (ACState N G E) where
  sub x y := ⟨x.pGen - y.pGen, x.qGen - y.qGen, x.pFr - y.pFr, x.qFr - y.qFr,
    x.pTo - y.pTo, x.qTo - y.qTo, x.cDiag - y.cDiag, x.cBranch - y.cBranch,
    x.sBranch - y.sBranch, x.vRe - y.vRe, x.vIm - y.vIm⟩
instance {M : Type*} [SMul M ℝ] : SMul M (ACState N G E) where
  smul c x := ⟨c • x.pGen, c • x.qGen, c • x.pFr, c • x.qFr, c • x.pTo, c • x.qTo,
    c • x.cDiag, c • x.cBranch, c • x.sBranch, c • x.vRe, c • x.vIm⟩

@[simp, grind =] lemma zero_pGen : (0 : ACState N G E).pGen = 0 := rfl
@[simp, grind =] lemma zero_qGen : (0 : ACState N G E).qGen = 0 := rfl
@[simp, grind =] lemma zero_pFr : (0 : ACState N G E).pFr = 0 := rfl
@[simp, grind =] lemma zero_qFr : (0 : ACState N G E).qFr = 0 := rfl
@[simp, grind =] lemma zero_pTo : (0 : ACState N G E).pTo = 0 := rfl
@[simp, grind =] lemma zero_qTo : (0 : ACState N G E).qTo = 0 := rfl
@[simp, grind =] lemma zero_cDiag : (0 : ACState N G E).cDiag = 0 := rfl
@[simp, grind =] lemma zero_cBranch : (0 : ACState N G E).cBranch = 0 := rfl
@[simp, grind =] lemma zero_sBranch : (0 : ACState N G E).sBranch = 0 := rfl
@[simp, grind =] lemma zero_vRe : (0 : ACState N G E).vRe = 0 := rfl
@[simp, grind =] lemma zero_vIm : (0 : ACState N G E).vIm = 0 := rfl
@[simp, grind =] lemma add_pGen (x y : ACState N G E) : (x + y).pGen = x.pGen + y.pGen := rfl
@[simp, grind =] lemma add_qGen (x y : ACState N G E) : (x + y).qGen = x.qGen + y.qGen := rfl
@[simp, grind =] lemma add_pFr (x y : ACState N G E) : (x + y).pFr = x.pFr + y.pFr := rfl
@[simp, grind =] lemma add_qFr (x y : ACState N G E) : (x + y).qFr = x.qFr + y.qFr := rfl
@[simp, grind =] lemma add_pTo (x y : ACState N G E) : (x + y).pTo = x.pTo + y.pTo := rfl
@[simp, grind =] lemma add_qTo (x y : ACState N G E) : (x + y).qTo = x.qTo + y.qTo := rfl
@[simp, grind =] lemma add_cDiag (x y : ACState N G E) : (x + y).cDiag = x.cDiag + y.cDiag := rfl
@[simp, grind =] lemma add_cBranch (x y : ACState N G E) :
    (x + y).cBranch = x.cBranch + y.cBranch := rfl
@[simp, grind =] lemma add_sBranch (x y : ACState N G E) :
    (x + y).sBranch = x.sBranch + y.sBranch := rfl
@[simp, grind =] lemma add_vRe (x y : ACState N G E) : (x + y).vRe = x.vRe + y.vRe := rfl
@[simp, grind =] lemma add_vIm (x y : ACState N G E) : (x + y).vIm = x.vIm + y.vIm := rfl
@[simp, grind =] lemma neg_pGen (x : ACState N G E) : (-x).pGen = -x.pGen := rfl
@[simp, grind =] lemma neg_qGen (x : ACState N G E) : (-x).qGen = -x.qGen := rfl
@[simp, grind =] lemma neg_pFr (x : ACState N G E) : (-x).pFr = -x.pFr := rfl
@[simp, grind =] lemma neg_qFr (x : ACState N G E) : (-x).qFr = -x.qFr := rfl
@[simp, grind =] lemma neg_pTo (x : ACState N G E) : (-x).pTo = -x.pTo := rfl
@[simp, grind =] lemma neg_qTo (x : ACState N G E) : (-x).qTo = -x.qTo := rfl
@[simp, grind =] lemma neg_cDiag (x : ACState N G E) : (-x).cDiag = -x.cDiag := rfl
@[simp, grind =] lemma neg_cBranch (x : ACState N G E) : (-x).cBranch = -x.cBranch := rfl
@[simp, grind =] lemma neg_sBranch (x : ACState N G E) : (-x).sBranch = -x.sBranch := rfl
@[simp, grind =] lemma neg_vRe (x : ACState N G E) : (-x).vRe = -x.vRe := rfl
@[simp, grind =] lemma neg_vIm (x : ACState N G E) : (-x).vIm = -x.vIm := rfl
@[simp, grind =] lemma sub_pGen (x y : ACState N G E) : (x - y).pGen = x.pGen - y.pGen := rfl
@[simp, grind =] lemma sub_qGen (x y : ACState N G E) : (x - y).qGen = x.qGen - y.qGen := rfl
@[simp, grind =] lemma sub_pFr (x y : ACState N G E) : (x - y).pFr = x.pFr - y.pFr := rfl
@[simp, grind =] lemma sub_qFr (x y : ACState N G E) : (x - y).qFr = x.qFr - y.qFr := rfl
@[simp, grind =] lemma sub_pTo (x y : ACState N G E) : (x - y).pTo = x.pTo - y.pTo := rfl
@[simp, grind =] lemma sub_qTo (x y : ACState N G E) : (x - y).qTo = x.qTo - y.qTo := rfl
@[simp, grind =] lemma sub_cDiag (x y : ACState N G E) : (x - y).cDiag = x.cDiag - y.cDiag := rfl
@[simp, grind =] lemma sub_cBranch (x y : ACState N G E) :
    (x - y).cBranch = x.cBranch - y.cBranch := rfl
@[simp, grind =] lemma sub_sBranch (x y : ACState N G E) :
    (x - y).sBranch = x.sBranch - y.sBranch := rfl
@[simp, grind =] lemma sub_vRe (x y : ACState N G E) : (x - y).vRe = x.vRe - y.vRe := rfl
@[simp, grind =] lemma sub_vIm (x y : ACState N G E) : (x - y).vIm = x.vIm - y.vIm := rfl
@[simp, grind =] lemma smul_pGen {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).pGen = c • x.pGen := rfl
@[simp, grind =] lemma smul_qGen {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).qGen = c • x.qGen := rfl
@[simp, grind =] lemma smul_pFr {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).pFr = c • x.pFr := rfl
@[simp, grind =] lemma smul_qFr {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).qFr = c • x.qFr := rfl
@[simp, grind =] lemma smul_pTo {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).pTo = c • x.pTo := rfl
@[simp, grind =] lemma smul_qTo {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).qTo = c • x.qTo := rfl
@[simp, grind =] lemma smul_cDiag {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).cDiag = c • x.cDiag := rfl
@[simp, grind =] lemma smul_cBranch {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).cBranch = c • x.cBranch := rfl
@[simp, grind =] lemma smul_sBranch {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).sBranch = c • x.sBranch := rfl
@[simp, grind =] lemma smul_vRe {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).vRe = c • x.vRe := rfl
@[simp, grind =] lemma smul_vIm {M : Type*} [SMul M ℝ] (c : M) (x : ACState N G E) :
    (c • x).vIm = c • x.vIm := rfl

instance : AddCommGroup (ACState N G E) :=
  (coordEquiv N G E).injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `ACState N G E` and `ACStateCoord N G E`. -/
def addEquiv (N G E : Type*) : ACState N G E ≃+ ACStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl }

instance : Module ℝ (ACState N G E) :=
  (coordEquiv N G E).injective.module ℝ (addEquiv N G E).toAddMonoidHom (fun _ _ ↦ rfl)

/-- Canonical real linear isomorphism between `ACState N G E` and `ACStateCoord N G E`. -/
def linearEquiv (N G E : Type*) : ACState N G E ≃ₗ[ℝ] ACStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma linearEquiv_apply (x : ACState N G E) :
    linearEquiv N G E x = coordEquiv N G E x := rfl
@[simp, grind =] lemma linearEquiv_symm_apply (y : ACStateCoord N G E) :
    (linearEquiv N G E).symm y = (coordEquiv N G E).symm y := rfl

/-- Product topology on `ACState N G E` induced from `ACStateCoord N G E` via `coordEquiv`. -/
instance : TopologicalSpace (ACState N G E) :=
  TopologicalSpace.induced (coordEquiv N G E) inferInstance

/-- `ACState.coordEquiv` is topologically inducing by definition of the induced topology. -/
theorem isInducing_coordEquiv : Topology.IsInducing (coordEquiv N G E) := ⟨rfl⟩

/-- Canonical homeomorphism between `ACState N G E` and `ACStateCoord N G E`. -/
def homeomorph (N G E : Type*) : ACState N G E ≃ₜ ACStateCoord N G E where
  toEquiv := coordEquiv N G E
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] lemma homeomorph_apply (x : ACState N G E) :
    homeomorph N G E x = coordEquiv N G E x := rfl
@[simp, grind =] lemma homeomorph_symm_apply (y : ACStateCoord N G E) :
    (homeomorph N G E).symm y = (coordEquiv N G E).symm y := rfl

instance : T2Space (ACState N G E) := (homeomorph N G E).isEmbedding.t2Space
instance : IsTopologicalAddGroup (ACState N G E) :=
  Topology.IsInducing.isTopologicalAddGroup (addEquiv N G E).toAddMonoidHom isInducing_coordEquiv
instance : ContinuousSMul ℝ (ACState N G E) :=
  Topology.IsInducing.continuousSMul isInducing_coordEquiv continuous_id fun {_ _} ↦ rfl

/-- Continuity criterion for maps into `ACState N G E` via coordinatewise continuity. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {pGen qGen : X → G → ℝ} {pFr qFr pTo qTo : X → E → ℝ} {cDiag : X → N → ℝ}
    {cBranch sBranch : X → E → ℝ} {vRe vIm : X → N → ℝ}
    (hpGen : Continuous pGen) (hqGen : Continuous qGen)
    (hpFr : Continuous pFr) (hqFr : Continuous qFr)
    (hpTo : Continuous pTo) (hqTo : Continuous qTo)
    (hcDiag : Continuous cDiag) (hcBranch : Continuous cBranch)
    (hsBranch : Continuous sBranch) (hvRe : Continuous vRe) (hvIm : Continuous vIm) :
    Continuous (fun a ↦ ACState.mk (pGen a) (qGen a) (pFr a) (qFr a) (pTo a) (qTo a)
      (cDiag a) (cBranch a) (sBranch a) (vRe a) (vIm a)) := by
  rw [continuous_induced_rng]
  exact hpGen.prodMk (hqGen.prodMk (hpFr.prodMk (hqFr.prodMk (hpTo.prodMk (hqTo.prodMk
    (hcDiag.prodMk (hcBranch.prodMk (hsBranch.prodMk (hvRe.prodMk hvIm)))))))))

private theorem continuous_coordEquiv : Continuous (coordEquiv N G E) :=
  (homeomorph N G E).continuous

@[fun_prop] theorem continuous_pGen : Continuous (ACState.pGen (N := N) (G := G) (E := E)) :=
  continuous_fst.comp continuous_coordEquiv
@[fun_prop] theorem continuous_qGen : Continuous (ACState.qGen (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp continuous_snd).comp continuous_coordEquiv
@[fun_prop] theorem continuous_pFr : Continuous (ACState.pFr (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp continuous_coordEquiv
@[fun_prop] theorem continuous_qFr : Continuous (ACState.qFr (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
    continuous_coordEquiv
@[fun_prop] theorem continuous_pTo : Continuous (ACState.pTo (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd)))).comp continuous_coordEquiv
@[fun_prop] theorem continuous_qTo : Continuous (ACState.qTo (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))))).comp continuous_coordEquiv
@[fun_prop] theorem continuous_cDiag : Continuous (ACState.cDiag (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).comp continuous_coordEquiv
@[fun_prop] theorem continuous_cBranch : Continuous (ACState.cBranch (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))).comp
    continuous_coordEquiv
@[fun_prop] theorem continuous_sBranch : Continuous (ACState.sBranch (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))))))).comp continuous_coordEquiv
@[fun_prop] theorem continuous_vRe : Continuous (ACState.vRe (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))))))))).comp continuous_coordEquiv
@[fun_prop] theorem continuous_vIm : Continuous (ACState.vIm (N := N) (G := G) (E := E)) :=
  (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))))))))).comp continuous_coordEquiv

@[fun_prop] theorem continuous_pGen_apply (k : G) :
    Continuous (fun x : ACState N G E ↦ x.pGen k) := (continuous_apply k).comp continuous_pGen
@[fun_prop] theorem continuous_qGen_apply (k : G) :
    Continuous (fun x : ACState N G E ↦ x.qGen k) := (continuous_apply k).comp continuous_qGen
@[fun_prop] theorem continuous_pFr_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.pFr e) := (continuous_apply e).comp continuous_pFr
@[fun_prop] theorem continuous_qFr_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.qFr e) := (continuous_apply e).comp continuous_qFr
@[fun_prop] theorem continuous_pTo_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.pTo e) := (continuous_apply e).comp continuous_pTo
@[fun_prop] theorem continuous_qTo_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.qTo e) := (continuous_apply e).comp continuous_qTo
@[fun_prop] theorem continuous_cDiag_apply (i : N) :
    Continuous (fun x : ACState N G E ↦ x.cDiag i) := (continuous_apply i).comp continuous_cDiag
@[fun_prop] theorem continuous_cBranch_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.cBranch e) :=
  (continuous_apply e).comp continuous_cBranch
@[fun_prop] theorem continuous_sBranch_apply (e : E) :
    Continuous (fun x : ACState N G E ↦ x.sBranch e) :=
  (continuous_apply e).comp continuous_sBranch
@[fun_prop] theorem continuous_vRe_apply (i : N) :
    Continuous (fun x : ACState N G E ↦ x.vRe i) := (continuous_apply i).comp continuous_vRe
@[fun_prop] theorem continuous_vIm_apply (i : N) :
    Continuous (fun x : ACState N G E ↦ x.vIm i) := (continuous_apply i).comp continuous_vIm

/-- Linear coordinate projection onto `pGen`. -/
def pGenLM : ACState N G E →ₗ[ℝ] (G → ℝ) := ⟨⟨ACState.pGen, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `qGen`. -/
def qGenLM : ACState N G E →ₗ[ℝ] (G → ℝ) := ⟨⟨ACState.qGen, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `pFr`. -/
def pFrLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.pFr, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `qFr`. -/
def qFrLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.qFr, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `pTo`. -/
def pToLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.pTo, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `qTo`. -/
def qToLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.qTo, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `cDiag`. -/
def cDiagLM : ACState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ACState.cDiag, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `cBranch`. -/
def cBranchLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.cBranch, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `sBranch`. -/
def sBranchLM : ACState N G E →ₗ[ℝ] (E → ℝ) := ⟨⟨ACState.sBranch, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `vRe`. -/
def vReLM : ACState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ACState.vRe, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `vIm`. -/
def vImLM : ACState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ACState.vIm, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma pGenLM_apply (x : ACState N G E) : pGenLM x = x.pGen := rfl
@[simp, grind =] lemma qGenLM_apply (x : ACState N G E) : qGenLM x = x.qGen := rfl
@[simp, grind =] lemma pFrLM_apply (x : ACState N G E) : pFrLM x = x.pFr := rfl
@[simp, grind =] lemma qFrLM_apply (x : ACState N G E) : qFrLM x = x.qFr := rfl
@[simp, grind =] lemma pToLM_apply (x : ACState N G E) : pToLM x = x.pTo := rfl
@[simp, grind =] lemma qToLM_apply (x : ACState N G E) : qToLM x = x.qTo := rfl
@[simp, grind =] lemma cDiagLM_apply (x : ACState N G E) : cDiagLM x = x.cDiag := rfl
@[simp, grind =] lemma cBranchLM_apply (x : ACState N G E) : cBranchLM x = x.cBranch := rfl
@[simp, grind =] lemma sBranchLM_apply (x : ACState N G E) : sBranchLM x = x.sBranch := rfl
@[simp, grind =] lemma vReLM_apply (x : ACState N G E) : vReLM x = x.vRe := rfl
@[simp, grind =] lemma vImLM_apply (x : ACState N G E) : vImLM x = x.vIm := rfl

end AlgebraAndTopology

end ACState

/-! ### Nodal power aggregations and fiberwise conservation -/

section NodalAggregations

variable {N G E : Type*}

/-- Total active power `∑_{k ∈ 𝒢_i} p_k^g` generated at bus `i`, without requiring
`[DecidableEq N]`. -/
noncomputable def nodalGenActive [Fintype G] (grid : PowerGrid N G E) (pGen : G → ℝ) (i : N) :
    ℝ := by
  classical exact ∑ k : G with grid.genBus k = i, pGen k

lemma nodalGenActive_def [Fintype G] (grid : PowerGrid N G E) (pGen : G → ℝ) (i : N) :
    nodalGenActive grid pGen i =
      @Finset.sum G ℝ _ (@Finset.filter G (fun k ↦ grid.genBus k = i)
        (Classical.decPred _) Finset.univ) pGen := rfl

theorem nodalGenActive_eq_sum_filter [Fintype G] [DecidableEq N]
    (grid : PowerGrid N G E) (pGen : G → ℝ) (i : N) :
    nodalGenActive grid pGen i = ∑ k : G with grid.genBus k = i, pGen k := by
  rw [nodalGenActive_def]; congr 1; ext k; simp

theorem nodalGenActive_eq_sum_ite [Fintype G] [DecidableEq N]
    (grid : PowerGrid N G E) (pGen : G → ℝ) (i : N) :
    nodalGenActive grid pGen i = ∑ k : G, if grid.genBus k = i then pGen k else 0 := by
  rw [nodalGenActive_eq_sum_filter, Finset.sum_filter]

@[simp, grind =] theorem nodalGenActive_zero [Fintype G] (grid : PowerGrid N G E) (i : N) :
    nodalGenActive grid 0 i = 0 := by classical simp [nodalGenActive_eq_sum_filter]
@[simp, grind =] theorem nodalGenActive_add [Fintype G] (grid : PowerGrid N G E)
    (p₁ p₂ : G → ℝ) (i : N) :
    nodalGenActive grid (p₁ + p₂) i = nodalGenActive grid p₁ i + nodalGenActive grid p₂ i := by
  classical simp [nodalGenActive_eq_sum_filter, Finset.sum_add_distrib]
@[simp, grind =] theorem nodalGenActive_neg [Fintype G] (grid : PowerGrid N G E)
    (pGen : G → ℝ) (i : N) :
    nodalGenActive grid (-pGen) i = -nodalGenActive grid pGen i := by
  classical simp [nodalGenActive_eq_sum_filter, Finset.sum_neg_distrib]
@[simp, grind =] theorem nodalGenActive_sub [Fintype G] (grid : PowerGrid N G E)
    (p₁ p₂ : G → ℝ) (i : N) :
    nodalGenActive grid (p₁ - p₂) i = nodalGenActive grid p₁ i - nodalGenActive grid p₂ i := by
  classical simp [nodalGenActive_eq_sum_filter, Finset.sum_sub_distrib]
@[simp, grind =] theorem nodalGenActive_smul [Fintype G] (grid : PowerGrid N G E)
    (c : ℝ) (pGen : G → ℝ) (i : N) :
    nodalGenActive grid (c • pGen) i = c * nodalGenActive grid pGen i := by
  classical simp [nodalGenActive_eq_sum_filter, Finset.mul_sum]

theorem nodalGenActive_congr [Fintype G] (grid : PowerGrid N G E) {p₁ p₂ : G → ℝ} {i : N}
    (h : ∀ k : G, grid.genBus k = i → p₁ k = p₂ k) :
    nodalGenActive grid p₁ i = nodalGenActive grid p₂ i := by
  classical
  rw [nodalGenActive_eq_sum_filter, nodalGenActive_eq_sum_filter]
  exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_filter.mp hk).2

/-- Real linear functional evaluating `nodalGenActive grid · i`. -/
noncomputable def nodalGenActiveLM [Fintype G] (grid : PowerGrid N G E) (i : N) :
    (G → ℝ) →ₗ[ℝ] ℝ where
  toFun pGen := nodalGenActive grid pGen i
  map_add' p₁ p₂ := nodalGenActive_add grid p₁ p₂ i
  map_smul' c pGen := nodalGenActive_smul grid c pGen i

@[simp, grind =] lemma nodalGenActiveLM_apply [Fintype G] (grid : PowerGrid N G E) (i : N)
    (pGen : G → ℝ) : nodalGenActiveLM grid i pGen = nodalGenActive grid pGen i := rfl

@[fun_prop] theorem continuous_nodalGenActive [Fintype G] (grid : PowerGrid N G E) (i : N) :
    Continuous (fun pGen : G → ℝ ↦ nodalGenActive grid pGen i) := by
  classical simp_rw [nodalGenActive_eq_sum_filter]
  exact continuous_finsetSum _ fun k _ ↦ continuous_apply k

/-- Summing `nodalGenActive` across all buses recovers total system active generation. -/
@[simp, grind =] theorem sum_nodalGenActive [Fintype N] [Fintype G]
    (grid : PowerGrid N G E) (pGen : G → ℝ) :
    ∑ i : N, nodalGenActive grid pGen i = ∑ k : G, pGen k := by
  classical
  simp_rw [nodalGenActive_eq_sum_filter]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) pGen

/-- Total reactive power `∑_{k ∈ 𝒢_i} q_k^g` generated at bus `i`. -/
noncomputable def nodalGenReactive [Fintype G] (grid : PowerGrid N G E) (qGen : G → ℝ) (i : N) :
    ℝ := nodalGenActive grid qGen i
lemma nodalGenReactive_def [Fintype G] (grid : PowerGrid N G E) (qGen : G → ℝ) (i : N) :
    nodalGenReactive grid qGen i = nodalGenActive grid qGen i := rfl
theorem nodalGenReactive_eq_sum_filter [Fintype G] [DecidableEq N]
    (grid : PowerGrid N G E) (qGen : G → ℝ) (i : N) :
    nodalGenReactive grid qGen i = ∑ k : G with grid.genBus k = i, qGen k :=
  nodalGenActive_eq_sum_filter grid qGen i
@[simp, grind =] theorem nodalGenReactive_zero [Fintype G] (grid : PowerGrid N G E) (i : N) :
    nodalGenReactive grid 0 i = 0 := nodalGenActive_zero grid i
@[simp, grind =] theorem nodalGenReactive_add [Fintype G] (grid : PowerGrid N G E)
    (q₁ q₂ : G → ℝ) (i : N) :
    nodalGenReactive grid (q₁ + q₂) i = nodalGenReactive grid q₁ i + nodalGenReactive grid q₂ i :=
  nodalGenActive_add grid q₁ q₂ i
@[simp, grind =] theorem nodalGenReactive_neg [Fintype G] (grid : PowerGrid N G E)
    (qGen : G → ℝ) (i : N) :
    nodalGenReactive grid (-qGen) i = -nodalGenReactive grid qGen i :=
  nodalGenActive_neg grid qGen i
@[simp, grind =] theorem nodalGenReactive_sub [Fintype G] (grid : PowerGrid N G E)
    (q₁ q₂ : G → ℝ) (i : N) :
    nodalGenReactive grid (q₁ - q₂) i = nodalGenReactive grid q₁ i - nodalGenReactive grid q₂ i :=
  nodalGenActive_sub grid q₁ q₂ i
@[simp, grind =] theorem nodalGenReactive_smul [Fintype G] (grid : PowerGrid N G E)
    (c : ℝ) (qGen : G → ℝ) (i : N) :
    nodalGenReactive grid (c • qGen) i = c * nodalGenReactive grid qGen i :=
  nodalGenActive_smul grid c qGen i
theorem nodalGenReactive_congr [Fintype G] (grid : PowerGrid N G E) {q₁ q₂ : G → ℝ} {i : N}
    (h : ∀ k : G, grid.genBus k = i → q₁ k = q₂ k) :
    nodalGenReactive grid q₁ i = nodalGenReactive grid q₂ i := nodalGenActive_congr grid h
@[fun_prop] theorem continuous_nodalGenReactive [Fintype G] (grid : PowerGrid N G E) (i : N) :
    Continuous (fun qGen : G → ℝ ↦ nodalGenReactive grid qGen i) :=
  continuous_nodalGenActive grid i
@[simp, grind =] theorem sum_nodalGenReactive [Fintype N] [Fintype G]
    (grid : PowerGrid N G E) (qGen : G → ℝ) :
    ∑ i : N, nodalGenReactive grid qGen i = ∑ k : G, qGen k := sum_nodalGenActive grid qGen

/-- Net active power leaving bus `i` across all incident branches `e ∈ ℰ_i`. -/
noncomputable def nodalBranchActiveOut [Fintype E]
    (grid : PowerGrid N G E) (pFr pTo : E → ℝ) (i : N) : ℝ := by
  classical
  exact (∑ e : E with grid.busFrom e = i, pFr e) + (∑ e : E with grid.busTo e = i, pTo e)

lemma nodalBranchActiveOut_def [Fintype E] (grid : PowerGrid N G E) (pFr pTo : E → ℝ) (i : N) :
    nodalBranchActiveOut grid pFr pTo i =
      @Finset.sum E ℝ _ (@Finset.filter E (fun e ↦ grid.busFrom e = i)
        (Classical.decPred _) Finset.univ) pFr +
      @Finset.sum E ℝ _ (@Finset.filter E (fun e ↦ grid.busTo e = i)
        (Classical.decPred _) Finset.univ) pTo := rfl

theorem nodalBranchActiveOut_eq_sum_filter [Fintype E] [DecidableEq N]
    (grid : PowerGrid N G E) (pFr pTo : E → ℝ) (i : N) :
    nodalBranchActiveOut grid pFr pTo i =
      (∑ e : E with grid.busFrom e = i, pFr e) + (∑ e : E with grid.busTo e = i, pTo e) := by
  rw [nodalBranchActiveOut_def]; congr 1 <;> (congr 1; ext e; simp)

@[simp, grind =] theorem nodalBranchActiveOut_zero [Fintype E] (grid : PowerGrid N G E) (i : N) :
    nodalBranchActiveOut grid 0 0 i = 0 := by classical simp [nodalBranchActiveOut_eq_sum_filter]
@[simp, grind =] theorem nodalBranchActiveOut_add [Fintype E] (grid : PowerGrid N G E)
    (pFr₁ pFr₂ pTo₁ pTo₂ : E → ℝ) (i : N) :
    nodalBranchActiveOut grid (pFr₁ + pFr₂) (pTo₁ + pTo₂) i =
      nodalBranchActiveOut grid pFr₁ pTo₁ i + nodalBranchActiveOut grid pFr₂ pTo₂ i := by
  classical simp only [nodalBranchActiveOut_eq_sum_filter, Pi.add_apply, Finset.sum_add_distrib]
  ring
@[simp, grind =] theorem nodalBranchActiveOut_neg [Fintype E] (grid : PowerGrid N G E)
    (pFr pTo : E → ℝ) (i : N) :
    nodalBranchActiveOut grid (-pFr) (-pTo) i = -nodalBranchActiveOut grid pFr pTo i := by
  classical simp only [nodalBranchActiveOut_eq_sum_filter, Pi.neg_apply, Finset.sum_neg_distrib]
  ring
@[simp, grind =] theorem nodalBranchActiveOut_sub [Fintype E] (grid : PowerGrid N G E)
    (pFr₁ pFr₂ pTo₁ pTo₂ : E → ℝ) (i : N) :
    nodalBranchActiveOut grid (pFr₁ - pFr₂) (pTo₁ - pTo₂) i =
      nodalBranchActiveOut grid pFr₁ pTo₁ i - nodalBranchActiveOut grid pFr₂ pTo₂ i := by
  classical simp only [nodalBranchActiveOut_eq_sum_filter, Pi.sub_apply, Finset.sum_sub_distrib]
  ring
@[simp, grind =] theorem nodalBranchActiveOut_smul [Fintype E] (grid : PowerGrid N G E)
    (c : ℝ) (pFr pTo : E → ℝ) (i : N) :
    nodalBranchActiveOut grid (c • pFr) (c • pTo) i = c * nodalBranchActiveOut grid pFr pTo i := by
  classical
  simp only [nodalBranchActiveOut_eq_sum_filter, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem nodalBranchActiveOut_congr [Fintype E] (grid : PowerGrid N G E)
    {pFr₁ pFr₂ pTo₁ pTo₂ : E → ℝ} {i : N}
    (hFr : ∀ e : E, grid.busFrom e = i → pFr₁ e = pFr₂ e)
    (hTo : ∀ e : E, grid.busTo e = i → pTo₁ e = pTo₂ e) :
    nodalBranchActiveOut grid pFr₁ pTo₁ i = nodalBranchActiveOut grid pFr₂ pTo₂ i := by
  classical
  rw [nodalBranchActiveOut_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
  congr 1
  · exact Finset.sum_congr rfl fun e he ↦ hFr e (Finset.mem_filter.mp he).2
  · exact Finset.sum_congr rfl fun e he ↦ hTo e (Finset.mem_filter.mp he).2

/-- Real linear functional on `ACState N G E` evaluating outgoing branch active flow at bus `i`. -/
noncomputable def nodalBranchActiveOutLM [Fintype E] (grid : PowerGrid N G E) (i : N) :
    ACState N G E →ₗ[ℝ] ℝ where
  toFun x := nodalBranchActiveOut grid x.pFr x.pTo i
  map_add' x y := nodalBranchActiveOut_add grid x.pFr y.pFr x.pTo y.pTo i
  map_smul' c x := nodalBranchActiveOut_smul grid c x.pFr x.pTo i

@[simp, grind =] lemma nodalBranchActiveOutLM_apply [Fintype E] (grid : PowerGrid N G E) (i : N)
    (x : ACState N G E) :
    nodalBranchActiveOutLM grid i x = nodalBranchActiveOut grid x.pFr x.pTo i := rfl

@[fun_prop] theorem continuous_nodalBranchActiveOut [Fintype E] (grid : PowerGrid N G E) (i : N) :
    Continuous (fun x : ACState N G E ↦ nodalBranchActiveOut grid x.pFr x.pTo i) := by
  classical simp_rw [nodalBranchActiveOut_eq_sum_filter]
  exact (continuous_finsetSum _ fun e _ ↦ ACState.continuous_pFr_apply e).add
    (continuous_finsetSum _ fun e _ ↦ ACState.continuous_pTo_apply e)

/-- Summing outgoing active branch flows over all buses equals `∑ e : E, (pFr e + pTo e)`. -/
@[simp, grind =] theorem sum_nodalBranchActiveOut [Fintype N] [Fintype E]
    (grid : PowerGrid N G E) (pFr pTo : E → ℝ) :
    ∑ i : N, nodalBranchActiveOut grid pFr pTo i = ∑ e : E, (pFr e + pTo e) := by
  classical
  simp_rw [nodalBranchActiveOut_eq_sum_filter]
  have hFr : (∑ i : N, ∑ e : E with grid.busFrom e = i, pFr e) = ∑ e : E, pFr e :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) pFr
  have hTo : (∑ i : N, ∑ e : E with grid.busTo e = i, pTo e) = ∑ e : E, pTo e :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) pTo
  rw [Finset.sum_add_distrib, hFr, hTo, ← Finset.sum_add_distrib]

/-- Net reactive power leaving bus `i` across all incident branches `e ∈ ℰ_i`. -/
noncomputable def nodalBranchReactiveOut [Fintype E]
    (grid : PowerGrid N G E) (qFr qTo : E → ℝ) (i : N) : ℝ :=
  nodalBranchActiveOut grid qFr qTo i
lemma nodalBranchReactiveOut_def [Fintype E] (grid : PowerGrid N G E) (qFr qTo : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid qFr qTo i = nodalBranchActiveOut grid qFr qTo i := rfl
theorem nodalBranchReactiveOut_eq_sum_filter [Fintype E] [DecidableEq N]
    (grid : PowerGrid N G E) (qFr qTo : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid qFr qTo i =
      (∑ e : E with grid.busFrom e = i, qFr e) + (∑ e : E with grid.busTo e = i, qTo e) :=
  nodalBranchActiveOut_eq_sum_filter grid qFr qTo i
@[simp, grind =] theorem nodalBranchReactiveOut_zero [Fintype E] (grid : PowerGrid N G E) (i : N) :
    nodalBranchReactiveOut grid 0 0 i = 0 := nodalBranchActiveOut_zero grid i
@[simp, grind =] theorem nodalBranchReactiveOut_add [Fintype E] (grid : PowerGrid N G E)
    (qFr₁ qFr₂ qTo₁ qTo₂ : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid (qFr₁ + qFr₂) (qTo₁ + qTo₂) i =
      nodalBranchReactiveOut grid qFr₁ qTo₁ i + nodalBranchReactiveOut grid qFr₂ qTo₂ i :=
  nodalBranchActiveOut_add grid qFr₁ qFr₂ qTo₁ qTo₂ i
@[simp, grind =] theorem nodalBranchReactiveOut_neg [Fintype E] (grid : PowerGrid N G E)
    (qFr qTo : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid (-qFr) (-qTo) i = -nodalBranchReactiveOut grid qFr qTo i :=
  nodalBranchActiveOut_neg grid qFr qTo i
@[simp, grind =] theorem nodalBranchReactiveOut_sub [Fintype E] (grid : PowerGrid N G E)
    (qFr₁ qFr₂ qTo₁ qTo₂ : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid (qFr₁ - qFr₂) (qTo₁ - qTo₂) i =
      nodalBranchReactiveOut grid qFr₁ qTo₁ i - nodalBranchReactiveOut grid qFr₂ qTo₂ i :=
  nodalBranchActiveOut_sub grid qFr₁ qFr₂ qTo₁ qTo₂ i
@[simp, grind =] theorem nodalBranchReactiveOut_smul [Fintype E] (grid : PowerGrid N G E)
    (c : ℝ) (qFr qTo : E → ℝ) (i : N) :
    nodalBranchReactiveOut grid (c • qFr) (c • qTo) i =
      c * nodalBranchReactiveOut grid qFr qTo i :=
  nodalBranchActiveOut_smul grid c qFr qTo i
theorem nodalBranchReactiveOut_congr [Fintype E] (grid : PowerGrid N G E)
    {qFr₁ qFr₂ qTo₁ qTo₂ : E → ℝ} {i : N}
    (hFr : ∀ e : E, grid.busFrom e = i → qFr₁ e = qFr₂ e)
    (hTo : ∀ e : E, grid.busTo e = i → qTo₁ e = qTo₂ e) :
    nodalBranchReactiveOut grid qFr₁ qTo₁ i = nodalBranchReactiveOut grid qFr₂ qTo₂ i :=
  nodalBranchActiveOut_congr grid hFr hTo
@[fun_prop] theorem continuous_nodalBranchReactiveOut [Fintype E] (grid : PowerGrid N G E) (i : N) :
    Continuous (fun x : ACState N G E ↦ nodalBranchReactiveOut grid x.qFr x.qTo i) := by
  classical simp_rw [nodalBranchReactiveOut_eq_sum_filter]
  exact (continuous_finsetSum _ fun e _ ↦ ACState.continuous_qFr_apply e).add
    (continuous_finsetSum _ fun e _ ↦ ACState.continuous_qTo_apply e)
@[simp, grind =] theorem sum_nodalBranchReactiveOut [Fintype N] [Fintype E]
    (grid : PowerGrid N G E) (qFr qTo : E → ℝ) :
    ∑ i : N, nodalBranchReactiveOut grid qFr qTo i = ∑ e : E, (qFr e + qTo e) :=
  sum_nodalBranchActiveOut grid qFr qTo

end NodalAggregations

/-! ### AC-OPF objective, linear-conic operational core, and exact voltage lifting -/

section Constraints

variable {N G E : Type*}

/-- Total active power generation cost `∑_{k ∈ 𝒢} C_k(p_k^g)`. -/
def acObjective [Fintype G] (grid : PowerGrid N G E) (x : ACState N G E) : ℝ :=
  ∑ k : G, grid.genCost k (x.pGen k)
lemma acObjective_def [Fintype G] (grid : PowerGrid N G E) :
    acObjective grid = fun x : ACState N G E ↦ ∑ k : G, grid.genCost k (x.pGen k) := rfl
@[simp, grind =] lemma acObjective_apply [Fintype G] (grid : PowerGrid N G E)
    (x : ACState N G E) : acObjective grid x = ∑ k : G, grid.genCost k (x.pGen k) := rfl

/-- Nodal active power balance across all buses `i : N`. -/
def IsActivePowerBalance [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ i : N, nodalGenActive grid x.pGen i - grid.pDemand i - grid.gSh i * x.cDiag i =
    nodalBranchActiveOut grid x.pFr x.pTo i
lemma isActivePowerBalance_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsActivePowerBalance grid = fun x : ACState N G E ↦
      ∀ i : N, nodalGenActive grid x.pGen i - grid.pDemand i - grid.gSh i * x.cDiag i =
        nodalBranchActiveOut grid x.pFr x.pTo i := rfl
@[simp, grind =] lemma isActivePowerBalance_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsActivePowerBalance grid x ↔
      ∀ i : N, nodalGenActive grid x.pGen i - grid.pDemand i - grid.gSh i * x.cDiag i =
        nodalBranchActiveOut grid x.pFr x.pTo i := Iff.rfl

/-- Nodal reactive power balance across all buses `i : N`. -/
def IsReactivePowerBalance [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ i : N, nodalGenReactive grid x.qGen i - grid.qDemand i + grid.bSh i * x.cDiag i =
    nodalBranchReactiveOut grid x.qFr x.qTo i
lemma isReactivePowerBalance_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsReactivePowerBalance grid = fun x : ACState N G E ↦
      ∀ i : N, nodalGenReactive grid x.qGen i - grid.qDemand i + grid.bSh i * x.cDiag i =
        nodalBranchReactiveOut grid x.qFr x.qTo i := rfl
@[simp, grind =] lemma isReactivePowerBalance_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsReactivePowerBalance grid x ↔
      ∀ i : N, nodalGenReactive grid x.qGen i - grid.qDemand i + grid.bSh i * x.cDiag i =
        nodalBranchReactiveOut grid x.qFr x.qTo i := Iff.rfl

/-- Sending-end branch active power flow formula in lifted voltage coordinates. -/
noncomputable def branchActiveFromVal (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) : ℝ :=
  (grid.gSeries e / grid.tap e ^ 2) * cDiag (grid.busFrom e) -
    (grid.gSeries e / grid.tap e) * cBranch e + (grid.bSeries e / grid.tap e) * sBranch e
lemma branchActiveFromVal_def (grid : PowerGrid N G E) :
    branchActiveFromVal grid = fun cDiag cBranch sBranch e ↦
      (grid.gSeries e / grid.tap e ^ 2) * cDiag (grid.busFrom e) -
        (grid.gSeries e / grid.tap e) * cBranch e + (grid.bSeries e / grid.tap e) * sBranch e := rfl
@[simp, grind =] lemma branchActiveFromVal_apply (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) :
    branchActiveFromVal grid cDiag cBranch sBranch e =
      (grid.gSeries e / grid.tap e ^ 2) * cDiag (grid.busFrom e) -
        (grid.gSeries e / grid.tap e) * cBranch e + (grid.bSeries e / grid.tap e) * sBranch e := rfl

/-- Receiving-end branch active power flow formula in lifted voltage coordinates. -/
noncomputable def branchActiveToVal (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) : ℝ :=
  grid.gSeries e * cDiag (grid.busTo e) -
    (grid.gSeries e / grid.tap e) * cBranch e - (grid.bSeries e / grid.tap e) * sBranch e
lemma branchActiveToVal_def (grid : PowerGrid N G E) :
    branchActiveToVal grid = fun cDiag cBranch sBranch e ↦
      grid.gSeries e * cDiag (grid.busTo e) -
        (grid.gSeries e / grid.tap e) * cBranch e - (grid.bSeries e / grid.tap e) * sBranch e := rfl
@[simp, grind =] lemma branchActiveToVal_apply (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) :
    branchActiveToVal grid cDiag cBranch sBranch e =
      grid.gSeries e * cDiag (grid.busTo e) -
        (grid.gSeries e / grid.tap e) * cBranch e - (grid.bSeries e / grid.tap e) * sBranch e := rfl

/-- Sending-end branch reactive power flow formula in lifted voltage coordinates. -/
noncomputable def branchReactiveFromVal (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) : ℝ :=
  -((grid.bSeries e + grid.bLineSh e) / grid.tap e ^ 2) * cDiag (grid.busFrom e) +
    (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e
lemma branchReactiveFromVal_def (grid : PowerGrid N G E) :
    branchReactiveFromVal grid = fun cDiag cBranch sBranch e ↦
      -((grid.bSeries e + grid.bLineSh e) / grid.tap e ^ 2) * cDiag (grid.busFrom e) +
        (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e := rfl
@[simp, grind =] lemma branchReactiveFromVal_apply (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) :
    branchReactiveFromVal grid cDiag cBranch sBranch e =
      -((grid.bSeries e + grid.bLineSh e) / grid.tap e ^ 2) * cDiag (grid.busFrom e) +
        (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e := rfl

/-- Receiving-end branch reactive power flow formula in lifted voltage coordinates. -/
noncomputable def branchReactiveToVal (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) : ℝ :=
  -(grid.bSeries e + grid.bLineSh e) * cDiag (grid.busTo e) -
    (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e
lemma branchReactiveToVal_def (grid : PowerGrid N G E) :
    branchReactiveToVal grid = fun cDiag cBranch sBranch e ↦
      -(grid.bSeries e + grid.bLineSh e) * cDiag (grid.busTo e) -
        (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e := rfl
@[simp, grind =] lemma branchReactiveToVal_apply (grid : PowerGrid N G E)
    (cDiag : N → ℝ) (cBranch sBranch : E → ℝ) (e : E) :
    branchReactiveToVal grid cDiag cBranch sBranch e =
      -(grid.bSeries e + grid.bLineSh e) * cDiag (grid.busTo e) -
        (grid.gSeries e / grid.tap e) * sBranch e + (grid.bSeries e / grid.tap e) * cBranch e := rfl

/-- Sending-end active branch power flow equality on every branch `e : E`. -/
def IsBranchActiveFrom (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.pFr e = branchActiveFromVal grid x.cDiag x.cBranch x.sBranch e
lemma isBranchActiveFrom_def (grid : PowerGrid N G E) :
    IsBranchActiveFrom grid = fun x : ACState N G E ↦
      ∀ e : E, x.pFr e = branchActiveFromVal grid x.cDiag x.cBranch x.sBranch e := rfl
@[simp, grind =] lemma isBranchActiveFrom_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchActiveFrom grid x ↔
      ∀ e : E, x.pFr e = branchActiveFromVal grid x.cDiag x.cBranch x.sBranch e := Iff.rfl

/-- Receiving-end active branch power flow equality on every branch `e : E`. -/
def IsBranchActiveTo (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.pTo e = branchActiveToVal grid x.cDiag x.cBranch x.sBranch e
lemma isBranchActiveTo_def (grid : PowerGrid N G E) :
    IsBranchActiveTo grid = fun x : ACState N G E ↦
      ∀ e : E, x.pTo e = branchActiveToVal grid x.cDiag x.cBranch x.sBranch e := rfl
@[simp, grind =] lemma isBranchActiveTo_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchActiveTo grid x ↔
      ∀ e : E, x.pTo e = branchActiveToVal grid x.cDiag x.cBranch x.sBranch e := Iff.rfl

/-- Sending-end reactive branch power flow equality on every branch `e : E`. -/
def IsBranchReactiveFrom (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.qFr e = branchReactiveFromVal grid x.cDiag x.cBranch x.sBranch e
lemma isBranchReactiveFrom_def (grid : PowerGrid N G E) :
    IsBranchReactiveFrom grid = fun x : ACState N G E ↦
      ∀ e : E, x.qFr e = branchReactiveFromVal grid x.cDiag x.cBranch x.sBranch e := rfl
@[simp, grind =] lemma isBranchReactiveFrom_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchReactiveFrom grid x ↔
      ∀ e : E, x.qFr e = branchReactiveFromVal grid x.cDiag x.cBranch x.sBranch e := Iff.rfl

/-- Receiving-end reactive branch power flow equality on every branch `e : E`. -/
def IsBranchReactiveTo (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.qTo e = branchReactiveToVal grid x.cDiag x.cBranch x.sBranch e
lemma isBranchReactiveTo_def (grid : PowerGrid N G E) :
    IsBranchReactiveTo grid = fun x : ACState N G E ↦
      ∀ e : E, x.qTo e = branchReactiveToVal grid x.cDiag x.cBranch x.sBranch e := rfl
@[simp, grind =] lemma isBranchReactiveTo_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchReactiveTo grid x ↔
      ∀ e : E, x.qTo e = branchReactiveToVal grid x.cDiag x.cBranch x.sBranch e := Iff.rfl

/-- Complete linear branch power flow system across both sending and receiving ends. -/
def IsBranchPowerFlow (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsBranchActiveFrom grid x ∧ IsBranchActiveTo grid x ∧
    IsBranchReactiveFrom grid x ∧ IsBranchReactiveTo grid x
lemma isBranchPowerFlow_def (grid : PowerGrid N G E) :
    IsBranchPowerFlow grid = fun x : ACState N G E ↦
      IsBranchActiveFrom grid x ∧ IsBranchActiveTo grid x ∧
        IsBranchReactiveFrom grid x ∧ IsBranchReactiveTo grid x := rfl
@[simp, grind =] lemma isBranchPowerFlow_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchPowerFlow grid x ↔
      IsBranchActiveFrom grid x ∧ IsBranchActiveTo grid x ∧
        IsBranchReactiveFrom grid x ∧ IsBranchReactiveTo grid x := Iff.rfl

/-- Apparent power thermal capacity bounds at both sending and receiving ends of every branch. -/
def IsThermalBounded (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.pFr e ^ 2 + x.qFr e ^ 2 ≤ grid.sMax e ^ 2 ∧
    x.pTo e ^ 2 + x.qTo e ^ 2 ≤ grid.sMax e ^ 2
lemma isThermalBounded_def (grid : PowerGrid N G E) :
    IsThermalBounded grid = fun x : ACState N G E ↦
      ∀ e : E, x.pFr e ^ 2 + x.qFr e ^ 2 ≤ grid.sMax e ^ 2 ∧
        x.pTo e ^ 2 + x.qTo e ^ 2 ≤ grid.sMax e ^ 2 := rfl
@[simp, grind =] lemma isThermalBounded_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsThermalBounded grid x ↔
      ∀ e : E, x.pFr e ^ 2 + x.qFr e ^ 2 ≤ grid.sMax e ^ 2 ∧
        x.pTo e ^ 2 + x.qTo e ^ 2 ≤ grid.sMax e ^ 2 := Iff.rfl

/-- Under nonnegative thermal capacity limits `0 ≤ grid.sMax e`, `IsThermalBounded` is equivalent
to Lorentz second-order cone membership via `ProperCone.diskVec`. -/
theorem isThermalBounded_iff_mem_secondOrderCone (grid : PowerGrid N G E) (x : ACState N G E)
    (hsMax : ∀ e : E, 0 ≤ grid.sMax e) :
    IsThermalBounded grid x ↔
      ∀ e : E,
        ProperCone.diskVec (x.pFr e) (x.qFr e) (grid.sMax e) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
        ProperCone.diskVec (x.pTo e) (x.qTo e) (grid.sMax e) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isThermalBounded_iff]; refine forall_congr' fun e ↦ ?_
  simp [ProperCone.mem_secondOrderCone_diskVec_iff, hsMax e]

/-- Squared nodal voltage magnitude bounds `V̲_i^2 ≤ c_{ii} ≤ V̅_i^2`. -/
def IsVoltageMagBounded (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ i : N, grid.vMin i ^ 2 ≤ x.cDiag i ∧ x.cDiag i ≤ grid.vMax i ^ 2
lemma isVoltageMagBounded_def (grid : PowerGrid N G E) :
    IsVoltageMagBounded grid = fun x : ACState N G E ↦
      ∀ i : N, grid.vMin i ^ 2 ≤ x.cDiag i ∧ x.cDiag i ≤ grid.vMax i ^ 2 := rfl
@[simp, grind =] lemma isVoltageMagBounded_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsVoltageMagBounded grid x ↔
      ∀ i : N, grid.vMin i ^ 2 ≤ x.cDiag i ∧ x.cDiag i ≤ grid.vMax i ^ 2 := Iff.rfl

/-- Generator active power output box bounds `P̲_k ≤ p_k^g ≤ P̅_k`. -/
def IsActiveGenBounded (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ k : G, grid.pMin k ≤ x.pGen k ∧ x.pGen k ≤ grid.pMax k
lemma isActiveGenBounded_def (grid : PowerGrid N G E) :
    IsActiveGenBounded grid = fun x : ACState N G E ↦
      ∀ k : G, grid.pMin k ≤ x.pGen k ∧ x.pGen k ≤ grid.pMax k := rfl
@[simp, grind =] lemma isActiveGenBounded_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsActiveGenBounded grid x ↔
      ∀ k : G, grid.pMin k ≤ x.pGen k ∧ x.pGen k ≤ grid.pMax k := Iff.rfl

/-- Generator reactive power output box bounds `Q̲_k ≤ q_k^g ≤ Q̅_k`. -/
def IsReactiveGenBounded (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ k : G, grid.qMin k ≤ x.qGen k ∧ x.qGen k ≤ grid.qMax k
lemma isReactiveGenBounded_def (grid : PowerGrid N G E) :
    IsReactiveGenBounded grid = fun x : ACState N G E ↦
      ∀ k : G, grid.qMin k ≤ x.qGen k ∧ x.qGen k ≤ grid.qMax k := rfl
@[simp, grind =] lemma isReactiveGenBounded_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsReactiveGenBounded grid x ↔
      ∀ k : G, grid.qMin k ≤ x.qGen k ∧ x.qGen k ≤ grid.qMax k := Iff.rfl

/-- Shared branch-flow, thermal, voltage-magnitude, and generation box core. -/
def IsBranchOperationalCore (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsBranchPowerFlow grid x ∧ IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
    IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x
lemma isBranchOperationalCore_def (grid : PowerGrid N G E) :
    IsBranchOperationalCore grid = fun x : ACState N G E ↦
      IsBranchPowerFlow grid x ∧ IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
        IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x := rfl
@[simp, grind =] lemma isBranchOperationalCore_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsBranchOperationalCore grid x ↔
      IsBranchPowerFlow grid x ∧ IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
        IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x := Iff.rfl

/-- Set of states satisfying `IsBranchOperationalCore`. -/
def branchOperationalCoreSet (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsBranchOperationalCore grid x}
@[simp, grind =] lemma mem_branchOperationalCoreSet_iff
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ branchOperationalCoreSet grid ↔ IsBranchOperationalCore grid x := Iff.rfl

/-- Active-balance operational core combining `IsActivePowerBalance` with
`IsBranchOperationalCore`. -/
def IsActiveOperationalCore [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsActivePowerBalance grid x ∧ IsBranchOperationalCore grid x
lemma isActiveOperationalCore_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsActiveOperationalCore grid = fun x : ACState N G E ↦
      IsActivePowerBalance grid x ∧ IsBranchOperationalCore grid x := rfl
@[simp, grind =] lemma isActiveOperationalCore_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsActiveOperationalCore grid x ↔
      IsActivePowerBalance grid x ∧ IsBranchOperationalCore grid x := Iff.rfl

/-- Set of states satisfying `IsActiveOperationalCore`. -/
def activeOperationalCoreSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsActiveOperationalCore grid x}
@[simp, grind =] lemma mem_activeOperationalCoreSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ activeOperationalCoreSet grid ↔ IsActiveOperationalCore grid x := Iff.rfl

/-- Reactive-balance operational core combining `IsReactivePowerBalance` with
`IsBranchOperationalCore`. -/
def IsReactiveOperationalCore [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsReactivePowerBalance grid x ∧ IsBranchOperationalCore grid x
lemma isReactiveOperationalCore_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsReactiveOperationalCore grid = fun x : ACState N G E ↦
      IsReactivePowerBalance grid x ∧ IsBranchOperationalCore grid x := rfl
@[simp, grind =] lemma isReactiveOperationalCore_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsReactiveOperationalCore grid x ↔
      IsReactivePowerBalance grid x ∧ IsBranchOperationalCore grid x := Iff.rfl

/-- Set of states satisfying `IsReactiveOperationalCore`. -/
def reactiveOperationalCoreSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsReactiveOperationalCore grid x}
@[simp, grind =] lemma mem_reactiveOperationalCoreSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ reactiveOperationalCoreSet grid ↔ IsReactiveOperationalCore grid x := Iff.rfl

/-- Complete linear and conic constraint core `(1b)-(1k)` shared across OPF formulations. -/
def IsLinearConicCore [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsActivePowerBalance grid x ∧ IsReactivePowerBalance grid x ∧ IsBranchPowerFlow grid x ∧
    IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
    IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x
lemma isLinearConicCore_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsLinearConicCore grid = fun x : ACState N G E ↦
      IsActivePowerBalance grid x ∧ IsReactivePowerBalance grid x ∧ IsBranchPowerFlow grid x ∧
        IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
        IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x := rfl
@[simp, grind =] lemma isLinearConicCore_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsLinearConicCore grid x ↔
      IsActivePowerBalance grid x ∧ IsReactivePowerBalance grid x ∧ IsBranchPowerFlow grid x ∧
        IsThermalBounded grid x ∧ IsVoltageMagBounded grid x ∧
        IsActiveGenBounded grid x ∧ IsReactiveGenBounded grid x := Iff.rfl
theorem isLinearConicCore_iff_branchOperationalCore [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsLinearConicCore grid x ↔
      IsActivePowerBalance grid x ∧ IsReactivePowerBalance grid x ∧
        IsBranchOperationalCore grid x := Iff.rfl

/-- Set of states satisfying `IsLinearConicCore`. -/
def linearConicCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsLinearConicCore grid x}
lemma linearConicCoreSet_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    linearConicCoreSet grid = {x | IsLinearConicCore grid x} := rfl
@[simp, grind =] lemma mem_linearConicCoreSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ linearConicCoreSet grid ↔ IsLinearConicCore grid x := Iff.rfl

/-- Diagonal quadratic voltage lifting constraint `c_{ii} = (v_i^re)^2 + (v_i^im)^2`. -/
def IsDiagVoltageLift (x : ACState N G E) : Prop :=
  ∀ i : N, x.cDiag i = x.vRe i ^ 2 + x.vIm i ^ 2
lemma isDiagVoltageLift_def :
    IsDiagVoltageLift (N := N) (G := G) (E := E) = fun x ↦
      ∀ i : N, x.cDiag i = x.vRe i ^ 2 + x.vIm i ^ 2 := rfl
@[simp, grind =] lemma isDiagVoltageLift_iff (x : ACState N G E) :
    IsDiagVoltageLift x ↔ ∀ i : N, x.cDiag i = x.vRe i ^ 2 + x.vIm i ^ 2 := Iff.rfl

/-- Off-diagonal symmetric bilinear voltage lifting `c_{ij} = v_i^re v_j^re + v_i^im v_j^im`. -/
def IsCosVoltageLift (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.cBranch e =
    x.vRe (grid.busFrom e) * x.vRe (grid.busTo e) +
      x.vIm (grid.busFrom e) * x.vIm (grid.busTo e)
lemma isCosVoltageLift_def (grid : PowerGrid N G E) :
    IsCosVoltageLift grid = fun x : ACState N G E ↦
      ∀ e : E, x.cBranch e =
        x.vRe (grid.busFrom e) * x.vRe (grid.busTo e) +
          x.vIm (grid.busFrom e) * x.vIm (grid.busTo e) := rfl
@[simp, grind =] lemma isCosVoltageLift_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsCosVoltageLift grid x ↔
      ∀ e : E, x.cBranch e =
        x.vRe (grid.busFrom e) * x.vRe (grid.busTo e) +
          x.vIm (grid.busFrom e) * x.vIm (grid.busTo e) := Iff.rfl

/-- Off-diagonal skew-symmetric bilinear voltage lifting
`s_{ij} = v_i^re v_j^im - v_j^re v_i^im`. -/
def IsSinVoltageLift (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E, x.sBranch e =
    x.vRe (grid.busFrom e) * x.vIm (grid.busTo e) -
      x.vRe (grid.busTo e) * x.vIm (grid.busFrom e)
lemma isSinVoltageLift_def (grid : PowerGrid N G E) :
    IsSinVoltageLift grid = fun x : ACState N G E ↦
      ∀ e : E, x.sBranch e =
        x.vRe (grid.busFrom e) * x.vIm (grid.busTo e) -
          x.vRe (grid.busTo e) * x.vIm (grid.busFrom e) := rfl
@[simp, grind =] lemma isSinVoltageLift_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSinVoltageLift grid x ↔
      ∀ e : E, x.sBranch e =
        x.vRe (grid.busFrom e) * x.vIm (grid.busTo e) -
          x.vRe (grid.busTo e) * x.vIm (grid.busFrom e) := Iff.rfl

/-- Conjunction of the three exact quadratic/bilinear voltage lifting equations. -/
def IsExactVoltageLift (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsDiagVoltageLift x ∧ IsCosVoltageLift grid x ∧ IsSinVoltageLift grid x
lemma isExactVoltageLift_def (grid : PowerGrid N G E) :
    IsExactVoltageLift grid = fun x : ACState N G E ↦
      IsDiagVoltageLift x ∧ IsCosVoltageLift grid x ∧ IsSinVoltageLift grid x := rfl
@[simp, grind =] lemma isExactVoltageLift_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsExactVoltageLift grid x ↔
      IsDiagVoltageLift x ∧ IsCosVoltageLift grid x ∧ IsSinVoltageLift grid x := Iff.rfl

/-- Canonical lifted state constructed from `(pGen, qGen, vRe, vIm)`. -/
noncomputable def stateOfVoltages (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) : ACState N G E :=
  let cDiag : N → ℝ := fun i ↦ vRe i ^ 2 + vIm i ^ 2
  let cBranch : E → ℝ := fun e ↦
    vRe (grid.busFrom e) * vRe (grid.busTo e) + vIm (grid.busFrom e) * vIm (grid.busTo e)
  let sBranch : E → ℝ := fun e ↦
    vRe (grid.busFrom e) * vIm (grid.busTo e) - vRe (grid.busTo e) * vIm (grid.busFrom e)
  { pGen := pGen, qGen := qGen,
    pFr := branchActiveFromVal grid cDiag cBranch sBranch,
    qFr := branchReactiveFromVal grid cDiag cBranch sBranch,
    pTo := branchActiveToVal grid cDiag cBranch sBranch,
    qTo := branchReactiveToVal grid cDiag cBranch sBranch,
    cDiag := cDiag, cBranch := cBranch, sBranch := sBranch, vRe := vRe, vIm := vIm }

@[simp, grind =] lemma stateOfVoltages_pGen (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    (stateOfVoltages grid pGen qGen vRe vIm).pGen = pGen := rfl
@[simp, grind =] lemma stateOfVoltages_qGen (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    (stateOfVoltages grid pGen qGen vRe vIm).qGen = qGen := rfl
@[simp, grind =] lemma stateOfVoltages_vRe (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    (stateOfVoltages grid pGen qGen vRe vIm).vRe = vRe := rfl
@[simp, grind =] lemma stateOfVoltages_vIm (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    (stateOfVoltages grid pGen qGen vRe vIm).vIm = vIm := rfl
@[simp, grind =] lemma stateOfVoltages_cDiag (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (i : N) :
    (stateOfVoltages grid pGen qGen vRe vIm).cDiag i = vRe i ^ 2 + vIm i ^ 2 := rfl
@[simp, grind =] lemma stateOfVoltages_cBranch (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).cBranch e =
      vRe (grid.busFrom e) * vRe (grid.busTo e) +
        vIm (grid.busFrom e) * vIm (grid.busTo e) := rfl
@[simp, grind =] lemma stateOfVoltages_sBranch (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).sBranch e =
      vRe (grid.busFrom e) * vIm (grid.busTo e) -
        vRe (grid.busTo e) * vIm (grid.busFrom e) := rfl
@[simp, grind =] lemma stateOfVoltages_pFr (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).pFr e =
      branchActiveFromVal grid (stateOfVoltages grid pGen qGen vRe vIm).cDiag
        (stateOfVoltages grid pGen qGen vRe vIm).cBranch
        (stateOfVoltages grid pGen qGen vRe vIm).sBranch e := rfl
@[simp, grind =] lemma stateOfVoltages_pTo (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).pTo e =
      branchActiveToVal grid (stateOfVoltages grid pGen qGen vRe vIm).cDiag
        (stateOfVoltages grid pGen qGen vRe vIm).cBranch
        (stateOfVoltages grid pGen qGen vRe vIm).sBranch e := rfl
@[simp, grind =] lemma stateOfVoltages_qFr (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).qFr e =
      branchReactiveFromVal grid (stateOfVoltages grid pGen qGen vRe vIm).cDiag
        (stateOfVoltages grid pGen qGen vRe vIm).cBranch
        (stateOfVoltages grid pGen qGen vRe vIm).sBranch e := rfl
@[simp, grind =] lemma stateOfVoltages_qTo (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) (e : E) :
    (stateOfVoltages grid pGen qGen vRe vIm).qTo e =
      branchReactiveToVal grid (stateOfVoltages grid pGen qGen vRe vIm).cDiag
        (stateOfVoltages grid pGen qGen vRe vIm).cBranch
        (stateOfVoltages grid pGen qGen vRe vIm).sBranch e := rfl

theorem isExactVoltageLift_stateOfVoltages (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    IsExactVoltageLift grid (stateOfVoltages grid pGen qGen vRe vIm) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem isBranchPowerFlow_stateOfVoltages (grid : PowerGrid N G E)
    (pGen qGen : G → ℝ) (vRe vIm : N → ℝ) :
    IsBranchPowerFlow grid (stateOfVoltages grid pGen qGen vRe vIm) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem eq_stateOfVoltages_of_branchPowerFlow_exactVoltageLift
    {grid : PowerGrid N G E} {x : ACState N G E}
    (hflow : IsBranchPowerFlow grid x) (hlift : IsExactVoltageLift grid x) :
    x = stateOfVoltages grid x.pGen x.qGen x.vRe x.vIm := by
  have hcD : x.cDiag = (stateOfVoltages grid x.pGen x.qGen x.vRe x.vIm).cDiag := funext hlift.1
  have hcB : x.cBranch = (stateOfVoltages grid x.pGen x.qGen x.vRe x.vIm).cBranch :=
    funext hlift.2.1
  have hsB : x.sBranch = (stateOfVoltages grid x.pGen x.qGen x.vRe x.vIm).sBranch :=
    funext hlift.2.2
  ext k
  · rfl
  · rfl
  · rw [hflow.1 k, hcD, hcB, hsB]; rfl
  · rw [hflow.2.2.1 k, hcD, hcB, hsB]; rfl
  · rw [hflow.2.1 k, hcD, hcB, hsB]; rfl
  · rw [hflow.2.2.2 k, hcD, hcB, hsB]; rfl
  · exact congrFun hcD k
  · exact congrFun hcB k
  · exact congrFun hsB k
  · rfl
  · rfl

/-- Complete AC-OPF feasibility predicate combining `IsLinearConicCore` and
`IsExactVoltageLift`. -/
def IsACFeasible [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsLinearConicCore grid x ∧ IsExactVoltageLift grid x
lemma isACFeasible_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsACFeasible grid = fun x : ACState N G E ↦
      IsLinearConicCore grid x ∧ IsExactVoltageLift grid x := rfl
@[simp, grind =] lemma isACFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsACFeasible grid x ↔ IsLinearConicCore grid x ∧ IsExactVoltageLift grid x := Iff.rfl

/-- Feasible region of the lifted rectangular AC-OPF problem. -/
def acFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsACFeasible grid x}
lemma acFeasibleSet_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    acFeasibleSet grid = {x | IsACFeasible grid x} := rfl
@[simp, grind =] lemma mem_acFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ acFeasibleSet grid ↔ IsACFeasible grid x := Iff.rfl
lemma acFeasibleSet_subset_linearConicCoreSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) : acFeasibleSet grid ⊆ linearConicCoreSet grid :=
  fun _ hx ↦ hx.1

/-- Global optimality predicate for the AC-OPF problem. -/
def IsACOptimal [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) : Prop :=
  xStar ∈ acFeasibleSet grid ∧ ∀ x ∈ acFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x
lemma isACOptimal_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsACOptimal grid = fun xStar : ACState N G E ↦
      xStar ∈ acFeasibleSet grid ∧
        ∀ x ∈ acFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x := rfl
@[simp, grind =] lemma isACOptimal_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) :
    IsACOptimal grid xStar ↔
      xStar ∈ acFeasibleSet grid ∧
        ∀ x ∈ acFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x := Iff.rfl

/-- `IsACOptimal` is equivalent to feasible membership and `IsLeast` on objective values. -/
theorem isACOptimal_iff_isLeast [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) :
    IsACOptimal grid xStar ↔
      xStar ∈ acFeasibleSet grid ∧
        IsLeast (acObjective grid '' acFeasibleSet grid) (acObjective grid xStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨xStar, hfeas, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun x hx ↦ hlb ⟨x, hx, rfl⟩⟩

end Constraints


end Papers.arxiv_2501_05623
