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

public import Papers.arxiv_2501_05623.PowerFlowCore
public import Papers.arxiv_2501_05623.DispatchMetrics

/-!
# Photovoltaic Hosting Capacity Core State Space, Compactness, and Global Attainment

This module formalizes the network model, decision space, exact nonconvex formulation, operational
convexity, voltage sign-reversal nonconvexity, compactness, and global attainment for the
photovoltaic (PV) hosting capacity problem on electric distribution networks in Lean with standard
axioms:

1. **PV hosting capacity network and decision space**: `PVHCGrid` (combining `PowerGrid` with
   nodal PV active injection bounds `[pPvMin, pPvMax]` and substation root generators `rootGens`,
   plus `PVHCGrid.ofUniformBounds`), and `PVHCState` (combining `ACState` with nodal PV active
   injections `pPv`, equipped with its full real topological vector space structure, canonical
   coordinate homeomorphism, and linear coordinate projections `acLM` and `pPvLM`).
2. **Objectives, constraints, and optimality equivalences**: continuous linear functionals
   `totalPVHostingCapacity` and `pvhcObjective`, PV-augmented nodal active balance
   `IsPVHCActiveBalance` with network-wide active power conservation, PV injection bounds
   `IsPVGenBounded`, substation non-reverse flow `IsNoReverseSubstationFlow`, linear-conic
   operational core `IsPVHCOperationalCore` / `pvhcOperationalCoreSet`, exact nonconvex AC
   feasibility `IsPVHCFeasible` / `pvhcFeasibleSet`, and global optimality `IsPVHCOptimal` (proved
   equivalent to `IsLeast` of `pvhcObjective` and `IsGreatest` of `totalPVHostingCapacity`).
3. **Convexity of operational core, nonconvexity, compactness, and attainment**: convexity and
   closedness of `pvhcOperationalCoreSet`, voltage sign-reversal nonconvexity of
   `pvhcFeasibleSet` whenever at least one bus has `0 < vMin i`, unconditional closedness and
   compactness of `pvhcFeasibleSet` via `isCompact_pvhcStateBox`, and unconditional global
   attainment of maximum PV hosting capacity whenever `pvhcFeasibleSet` is nonempty.

## Main declarations

- `Papers.«arxiv-2501.05623».PVHCGrid`, `Papers.«arxiv-2501.05623».PVHCGrid.ofUniformBounds`,
  `Papers.«arxiv-2501.05623».PVHCState`, `Papers.«arxiv-2501.05623».totalPVHostingCapacity`,
  `Papers.«arxiv-2501.05623».pvhcObjective`, `Papers.«arxiv-2501.05623».IsPVHCActiveBalance`,
  `Papers.«arxiv-2501.05623».IsPVGenBounded`,
  `Papers.«arxiv-2501.05623».IsNoReverseSubstationFlow`,
  `Papers.«arxiv-2501.05623».IsPVHCOperationalCore`,
  `Papers.«arxiv-2501.05623».pvhcOperationalCoreSet`,
  `Papers.«arxiv-2501.05623».IsPVHCFeasible`, `Papers.«arxiv-2501.05623».pvhcFeasibleSet`,
  `Papers.«arxiv-2501.05623».IsPVHCOptimal`.
- `Papers.«arxiv-2501.05623».convex_pvhcOperationalCoreSet`,
  `Papers.«arxiv-2501.05623».isClosed_pvhcOperationalCoreSet`,
  `Papers.«arxiv-2501.05623».not_convex_pvhcFeasibleSet_of_pos_vMin`,
  `Papers.«arxiv-2501.05623».isClosed_pvhcFeasibleSet`,
  `Papers.«arxiv-2501.05623».isCompact_pvhcFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isPVHCOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_max_totalPVHostingCapacity_of_nonempty`.

## Source correspondence

Formalizes the first part of Section IV.B (`\label{eq:pvhc}`, `\label{eq:pvhost_a}`–
`\label{eq:pvhost_d}`, and decision variables `\Xi^{\rm PVHC}`, lines 579–600) of
`main.tex`; the QCAC approximation, SOC benchmark, flat-voltage
penalty frontier, and radial feeder witness continue in
`Papers.«arxiv-2501.05623».PVHostingCapacity`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. PV Hosting Capacity Network Parameters and Decision Space -/

/-- Electric distribution network parameters for the photovoltaic (PV) hosting capacity problem
over bus index type `N`, generator index type `G`, and directed branch index type `E`. -/
@[ext] structure PVHCGrid (N G E : Type*) where
  /-- Underlying AC electric power network parameters. -/
  baseGrid : PowerGrid N G E
  /-- Nodal lower bound on active PV power injection at bus `i`. -/
  pPvMin : N → ℝ
  /-- Nodal upper bound on active PV power injection at bus `i`. -/
  pPvMax : N → ℝ
  /-- Subset of generating units `𝒢_0` located at the feeder root substation. -/
  rootGens : Set G

namespace PVHCGrid

variable {N G E : Type*}

/-- Constructs a `PVHCGrid` with uniform scalar PV active power injection bounds `[pLo, pHi]`
across all buses `i : N` and root substation generator set `rootGens`. -/
def ofUniformBounds (baseGrid : PowerGrid N G E) (pLo pHi : ℝ) (rootGens : Set G) :
    PVHCGrid N G E where
  baseGrid := baseGrid
  pPvMin _ := pLo
  pPvMax _ := pHi
  rootGens := rootGens

lemma ofUniformBounds_def (baseGrid : PowerGrid N G E) (pLo pHi : ℝ) (rootGens : Set G) :
    ofUniformBounds baseGrid pLo pHi rootGens =
      ⟨baseGrid, fun _ ↦ pLo, fun _ ↦ pHi, rootGens⟩ := rfl
@[simp, grind =] lemma ofUniformBounds_baseGrid (baseGrid : PowerGrid N G E) (pLo pHi : ℝ)
    (rootGens : Set G) : (ofUniformBounds baseGrid pLo pHi rootGens).baseGrid = baseGrid := rfl
@[simp, grind =] lemma ofUniformBounds_pPvMin_apply (baseGrid : PowerGrid N G E) (pLo pHi : ℝ)
    (rootGens : Set G) (i : N) :
    (ofUniformBounds baseGrid pLo pHi rootGens).pPvMin i = pLo := rfl
@[simp, grind =] lemma ofUniformBounds_pPvMax_apply (baseGrid : PowerGrid N G E) (pLo pHi : ℝ)
    (rootGens : Set G) (i : N) :
    (ofUniformBounds baseGrid pLo pHi rootGens).pPvMax i = pHi := rfl
@[simp, grind =] lemma ofUniformBounds_rootGens (baseGrid : PowerGrid N G E) (pLo pHi : ℝ)
    (rootGens : Set G) : (ofUniformBounds baseGrid pLo pHi rootGens).rootGens = rootGens := rfl

end PVHCGrid

/-- Decision variable vector `Ξ^PVHC` for the PV hosting capacity problem, combining an AC
network state `ac` with nodal PV active power injections `pPv`. -/
@[ext] structure PVHCState (N G E : Type*) where
  /-- Lifted rectangular AC power flow state vector. -/
  ac : ACState N G E
  /-- Active power injected by PV generation at bus `i`. -/
  pPv : N → ℝ

/-- Ambient product space `ACState N G E × (N → ℝ)` canonically isomorphic to
`PVHCState N G E`. -/
abbrev PVHCStateCoord (N G E : Type*) : Type _ := ACState N G E × (N → ℝ)

namespace PVHCState

section AlgebraAndTopology

variable {N G E : Type*}

/-- Canonical bijection between `PVHCState N G E` and `PVHCStateCoord N G E`. -/
def coordEquiv (N G E : Type*) : PVHCState N G E ≃ PVHCStateCoord N G E where
  toFun y := (y.ac, y.pPv)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma coordEquiv_apply (y : PVHCState N G E) :
    coordEquiv N G E y = (y.ac, y.pPv) := rfl
@[simp, grind =] lemma coordEquiv_symm_apply (p : PVHCStateCoord N G E) :
    (coordEquiv N G E).symm p = ⟨p.1, p.2⟩ := rfl

/-- Zero state vector on `PVHCState N G E`. -/
instance : Zero (PVHCState N G E) where zero := ⟨0, 0⟩
/-- Default inhabited state vector on `PVHCState N G E`. -/
instance : Inhabited (PVHCState N G E) := ⟨0⟩
/-- Coordinatewise addition on `PVHCState N G E`. -/
instance : Add (PVHCState N G E) where add a b := ⟨a.ac + b.ac, a.pPv + b.pPv⟩
/-- Coordinatewise negation on `PVHCState N G E`. -/
instance : Neg (PVHCState N G E) where neg a := ⟨-a.ac, -a.pPv⟩
/-- Coordinatewise subtraction on `PVHCState N G E`. -/
instance : Sub (PVHCState N G E) where sub a b := ⟨a.ac - b.ac, a.pPv - b.pPv⟩
/-- Coordinatewise scalar multiplication on `PVHCState N G E`. -/
instance {M : Type*} [SMul M ℝ] : SMul M (PVHCState N G E) where
  smul c a := ⟨c • a.ac, c • a.pPv⟩

@[simp, grind =] lemma zero_ac : (0 : PVHCState N G E).ac = 0 := rfl
@[simp, grind =] lemma zero_pPv : (0 : PVHCState N G E).pPv = 0 := rfl
@[simp, grind =] lemma add_ac (a b : PVHCState N G E) : (a + b).ac = a.ac + b.ac := rfl
@[simp, grind =] lemma add_pPv (a b : PVHCState N G E) : (a + b).pPv = a.pPv + b.pPv := rfl
@[simp, grind =] lemma neg_ac (a : PVHCState N G E) : (-a).ac = -a.ac := rfl
@[simp, grind =] lemma neg_pPv (a : PVHCState N G E) : (-a).pPv = -a.pPv := rfl
@[simp, grind =] lemma sub_ac (a b : PVHCState N G E) : (a - b).ac = a.ac - b.ac := rfl
@[simp, grind =] lemma sub_pPv (a b : PVHCState N G E) : (a - b).pPv = a.pPv - b.pPv := rfl
@[simp, grind =] lemma smul_ac {M : Type*} [SMul M ℝ] (c : M) (a : PVHCState N G E) :
    (c • a).ac = c • a.ac := rfl
@[simp, grind =] lemma smul_pPv {M : Type*} [SMul M ℝ] (c : M) (a : PVHCState N G E) :
    (c • a).pPv = c • a.pPv := rfl

/-- Additive commutative group structure on `PVHCState N G E`. -/
instance : AddCommGroup (PVHCState N G E) :=
  (coordEquiv N G E).injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `PVHCState N G E` and `PVHCStateCoord N G E`. -/
def addEquiv (N G E : Type*) : PVHCState N G E ≃+ PVHCStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl }

/-- Real vector space structure on `PVHCState N G E`. -/
instance : Module ℝ (PVHCState N G E) :=
  (coordEquiv N G E).injective.module ℝ (addEquiv N G E).toAddMonoidHom (fun _ _ ↦ rfl)

/-- Canonical real linear isomorphism between `PVHCState N G E` and `PVHCStateCoord N G E`. -/
def linearEquiv (N G E : Type*) : PVHCState N G E ≃ₗ[ℝ] PVHCStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma linearEquiv_apply (y : PVHCState N G E) :
    linearEquiv N G E y = coordEquiv N G E y := rfl
@[simp, grind =] lemma linearEquiv_symm_apply (p : PVHCStateCoord N G E) :
    (linearEquiv N G E).symm p = (coordEquiv N G E).symm p := rfl

/-- Product topology on `PVHCState N G E` induced from `PVHCStateCoord N G E`. -/
instance : TopologicalSpace (PVHCState N G E) :=
  TopologicalSpace.induced (coordEquiv N G E) inferInstance

/-- `PVHCState.coordEquiv` is topologically inducing by definition of the induced topology. -/
theorem isInducing_coordEquiv : Topology.IsInducing (coordEquiv N G E) := ⟨rfl⟩

/-- Canonical homeomorphism between `PVHCState N G E` and `PVHCStateCoord N G E`. -/
def homeomorph (N G E : Type*) : PVHCState N G E ≃ₜ PVHCStateCoord N G E where
  toEquiv := coordEquiv N G E
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] lemma homeomorph_apply (y : PVHCState N G E) :
    homeomorph N G E y = coordEquiv N G E y := rfl
@[simp, grind =] lemma homeomorph_symm_apply (p : PVHCStateCoord N G E) :
    (homeomorph N G E).symm p = (coordEquiv N G E).symm p := rfl

/-- Hausdorff separation on `PVHCState N G E`. -/
instance : T2Space (PVHCState N G E) := (homeomorph N G E).isEmbedding.t2Space
/-- Topological additive group structure on `PVHCState N G E`. -/
instance : IsTopologicalAddGroup (PVHCState N G E) :=
  Topology.IsInducing.isTopologicalAddGroup (addEquiv N G E).toAddMonoidHom isInducing_coordEquiv
/-- Continuous real scalar multiplication on `PVHCState N G E`. -/
instance : ContinuousSMul ℝ (PVHCState N G E) :=
  Topology.IsInducing.continuousSMul isInducing_coordEquiv continuous_id fun {_ _} ↦ rfl

/-- Continuity criterion for maps into `PVHCState N G E` via coordinatewise continuity. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {ac : X → ACState N G E} {pPv : X → N → ℝ}
    (hac : Continuous ac) (hpPv : Continuous pPv) :
    Continuous (fun x ↦ PVHCState.mk (ac x) (pPv x)) := by
  rw [continuous_induced_rng]
  exact hac.prodMk hpPv

private theorem continuous_coordEquiv : Continuous (coordEquiv N G E) :=
  (homeomorph N G E).continuous

/-- Continuity of the AC state projection `PVHCState.ac`. -/
@[fun_prop] theorem continuous_ac : Continuous (PVHCState.ac (N := N) (G := G) (E := E)) :=
  continuous_fst.comp continuous_coordEquiv
/-- Continuity of the PV injection vector projection `PVHCState.pPv`. -/
@[fun_prop] theorem continuous_pPv : Continuous (PVHCState.pPv (N := N) (G := G) (E := E)) :=
  continuous_snd.comp continuous_coordEquiv
/-- Continuity of the bus-`i` PV injection evaluation `y ↦ y.pPv i`. -/
@[fun_prop] theorem continuous_pPv_apply (i : N) :
    Continuous (fun y : PVHCState N G E ↦ y.pPv i) :=
  (continuous_apply i).comp continuous_pPv

/-- Real linear coordinate projection from `PVHCState N G E` onto `ACState N G E`. -/
def acLM : PVHCState N G E →ₗ[ℝ] ACState N G E :=
  ⟨⟨PVHCState.ac, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Real linear coordinate projection from `PVHCState N G E` onto `N → ℝ`. -/
def pPvLM : PVHCState N G E →ₗ[ℝ] (N → ℝ) :=
  ⟨⟨PVHCState.pPv, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma acLM_apply (y : PVHCState N G E) : acLM y = y.ac := rfl
@[simp, grind =] lemma pPvLM_apply (y : PVHCState N G E) : pPvLM y = y.pPv := rfl

end AlgebraAndTopology

end PVHCState

/-! ### 2. Nonconvex PV Hosting Capacity Formulation, Compactness, and Global Attainment -/

section NonconvexPVHC

variable {N G E : Type*}

/-- Total active PV power `∑ i, y.pPv i` injected across all buses of the distribution feeder. -/
def totalPVHostingCapacity [Fintype N] (y : PVHCState N G E) : ℝ := ∑ i : N, y.pPv i
lemma totalPVHostingCapacity_def [Fintype N] :
    totalPVHostingCapacity (N := N) (G := G) (E := E) = fun y ↦ ∑ i : N, y.pPv i := rfl
@[simp, grind =] lemma totalPVHostingCapacity_apply [Fintype N] (y : PVHCState N G E) :
    totalPVHostingCapacity y = ∑ i : N, y.pPv i := rfl

/-- Zero-state vanishing of `totalPVHostingCapacity`. -/
theorem totalPVHostingCapacity_zero [Fintype N] :
    totalPVHostingCapacity (0 : PVHCState N G E) = 0 := by simp
/-- Additivity of `totalPVHostingCapacity`. -/
theorem totalPVHostingCapacity_add [Fintype N] (a b : PVHCState N G E) :
    totalPVHostingCapacity (a + b) = totalPVHostingCapacity a + totalPVHostingCapacity b := by
  simp [Finset.sum_add_distrib]
/-- Negation equivariance of `totalPVHostingCapacity`. -/
theorem totalPVHostingCapacity_neg [Fintype N] (a : PVHCState N G E) :
    totalPVHostingCapacity (-a) = -totalPVHostingCapacity a := by
  simp [Finset.sum_neg_distrib]
/-- Subtractivity of `totalPVHostingCapacity`. -/
theorem totalPVHostingCapacity_sub [Fintype N] (a b : PVHCState N G E) :
    totalPVHostingCapacity (a - b) = totalPVHostingCapacity a - totalPVHostingCapacity b := by
  simp [Finset.sum_sub_distrib]
/-- Real homogeneity of `totalPVHostingCapacity`. -/
theorem totalPVHostingCapacity_smul [Fintype N] (c : ℝ) (a : PVHCState N G E) :
    totalPVHostingCapacity (c • a) = c * totalPVHostingCapacity a := by
  simp [Finset.mul_sum]

/-- Real linear functional evaluating `totalPVHostingCapacity`. -/
def totalPVHostingCapacityLM [Fintype N] : PVHCState N G E →ₗ[ℝ] ℝ where
  toFun := totalPVHostingCapacity
  map_add' := totalPVHostingCapacity_add
  map_smul' := totalPVHostingCapacity_smul
@[simp, grind =] lemma totalPVHostingCapacityLM_apply [Fintype N] (y : PVHCState N G E) :
    totalPVHostingCapacityLM y = totalPVHostingCapacity y := rfl

/-- Continuity of `totalPVHostingCapacity` on `PVHCState N G E`. -/
@[fun_prop] theorem continuous_totalPVHostingCapacity [Fintype N] :
    Continuous (totalPVHostingCapacity (N := N) (G := G) (E := E)) := by
  rw [totalPVHostingCapacity_def]
  exact continuous_finsetSum _ fun i _ ↦ PVHCState.continuous_pPv_apply i

/-- Minimization objective `-∑ i, y.pPv i` of the PV hosting capacity problem. -/
def pvhcObjective [Fintype N] (y : PVHCState N G E) : ℝ := -totalPVHostingCapacity y
lemma pvhcObjective_def [Fintype N] :
    pvhcObjective (N := N) (G := G) (E := E) = fun y ↦ -totalPVHostingCapacity y := rfl
@[simp, grind =] lemma pvhcObjective_apply [Fintype N] (y : PVHCState N G E) :
    pvhcObjective y = -(∑ i : N, y.pPv i) := rfl

/-- Exact negation relation between `pvhcObjective` and `totalPVHostingCapacity`. -/
theorem pvhcObjective_eq_neg_totalPVHostingCapacity [Fintype N] (y : PVHCState N G E) :
    pvhcObjective y = -totalPVHostingCapacity y := rfl
/-- Additivity of `pvhcObjective`. -/
theorem pvhcObjective_add [Fintype N] (a b : PVHCState N G E) :
    pvhcObjective (a + b) = pvhcObjective a + pvhcObjective b := by
  simp only [pvhcObjective_eq_neg_totalPVHostingCapacity, totalPVHostingCapacity_add]; ring
/-- Real homogeneity of `pvhcObjective`. -/
theorem pvhcObjective_smul [Fintype N] (c : ℝ) (a : PVHCState N G E) :
    pvhcObjective (c • a) = c * pvhcObjective a := by
  simp only [pvhcObjective_eq_neg_totalPVHostingCapacity, totalPVHostingCapacity_smul]; ring

/-- Real linear functional evaluating `pvhcObjective`. -/
def pvhcObjectiveLM [Fintype N] : PVHCState N G E →ₗ[ℝ] ℝ := -totalPVHostingCapacityLM
@[simp, grind =] lemma pvhcObjectiveLM_apply [Fintype N] (y : PVHCState N G E) :
    pvhcObjectiveLM y = -(∑ i : N, y.pPv i) := rfl

/-- Continuity of `pvhcObjective` on `PVHCState N G E`. -/
@[fun_prop] theorem continuous_pvhcObjective [Fintype N] :
    Continuous (pvhcObjective (N := N) (G := G) (E := E)) :=
  continuous_totalPVHostingCapacity.neg

/-- PV-augmented nodal active power balance across all buses `i : N`. -/
def IsPVHCActiveBalance [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  ∀ i : N,
    nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
      grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i =
    nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i
lemma isPVHCActiveBalance_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCActiveBalance grid = fun y : PVHCState N G E ↦
      ∀ i : N,
        nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
          grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i =
        nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i := rfl
@[simp, grind =] lemma isPVHCActiveBalance_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsPVHCActiveBalance grid y ↔
      ∀ i : N,
        nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
          grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i =
        nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i := Iff.rfl

/-- With zero PV injection `pPv = 0`, `IsPVHCActiveBalance` reduces to `IsActivePowerBalance`. -/
theorem isPVHCActiveBalance_zero_pPv_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (x : ACState N G E) :
    IsPVHCActiveBalance grid ⟨x, 0⟩ ↔ IsActivePowerBalance grid.baseGrid x := by
  simp [isPVHCActiveBalance_iff, isActivePowerBalance_iff]

/-- **Network-wide PVHC active power conservation**: summing `IsPVHCActiveBalance` across all buses
equates total conventional plus PV active generation minus total load to total shunt and branch
active losses. -/
theorem sum_pGen_add_totalPVHostingCapacity_sub_sum_pDemand_eq [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {y : PVHCState N G E} (hbal : IsPVHCActiveBalance grid y) :
    (∑ k : G, y.ac.pGen k) + totalPVHostingCapacity y - (∑ i : N, grid.baseGrid.pDemand i) =
      (∑ i : N, grid.baseGrid.gSh i * y.ac.cDiag i) + ∑ e : E, (y.ac.pFr e + y.ac.pTo e) := by
  have hsum : ∑ i : N, (nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
      grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i) =
      ∑ i : N, nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i :=
    Finset.sum_congr rfl fun i _ ↦ hbal i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_nodalGenActive, sum_nodalBranchActiveOut, ← totalPVHostingCapacity_apply] at hsum
  linarith

/-- Nodal box bounds `grid.pPvMin i ≤ y.pPv i ≤ grid.pPvMax i` on PV active power injection. -/
def IsPVGenBounded (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  ∀ i : N, grid.pPvMin i ≤ y.pPv i ∧ y.pPv i ≤ grid.pPvMax i
lemma isPVGenBounded_def (grid : PVHCGrid N G E) :
    IsPVGenBounded grid = fun y : PVHCState N G E ↦
      ∀ i : N, grid.pPvMin i ≤ y.pPv i ∧ y.pPv i ≤ grid.pPvMax i := rfl
@[simp, grind =] lemma isPVGenBounded_iff (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsPVGenBounded grid y ↔
      ∀ i : N, grid.pPvMin i ≤ y.pPv i ∧ y.pPv i ≤ grid.pPvMax i := Iff.rfl

/-- Specialization of `IsPVGenBounded` to `PVHCGrid.ofUniformBounds`. -/
theorem isPVGenBounded_ofUniformBounds_iff (baseGrid : PowerGrid N G E) (pLo pHi : ℝ)
    (rootGens : Set G) (y : PVHCState N G E) :
    IsPVGenBounded (PVHCGrid.ofUniformBounds baseGrid pLo pHi rootGens) y ↔
      ∀ i : N, pLo ≤ y.pPv i ∧ y.pPv i ≤ pHi := by
  simp

/-- Summing `IsPVGenBounded` across all buses bounds `totalPVHostingCapacity` between total nodal
minimum and maximum PV capacities. -/
theorem totalPVHostingCapacity_mem_Icc_of_isPVGenBounded [Fintype N]
    {grid : PVHCGrid N G E} {y : PVHCState N G E} (hpv : IsPVGenBounded grid y) :
    (∑ i : N, grid.pPvMin i) ≤ totalPVHostingCapacity y ∧
      totalPVHostingCapacity y ≤ ∑ i : N, grid.pPvMax i :=
  ⟨Finset.sum_le_sum fun i _ ↦ (hpv i).1, Finset.sum_le_sum fun i _ ↦ (hpv i).2⟩

/-- Non-reverse substation active power flow constraint `0 ≤ y.ac.pGen k` for all root units
`k ∈ grid.rootGens`. -/
def IsNoReverseSubstationFlow (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  ∀ k ∈ grid.rootGens, 0 ≤ y.ac.pGen k
lemma isNoReverseSubstationFlow_def (grid : PVHCGrid N G E) :
    IsNoReverseSubstationFlow grid = fun y : PVHCState N G E ↦
      ∀ k ∈ grid.rootGens, 0 ≤ y.ac.pGen k := rfl
@[simp, grind =] lemma isNoReverseSubstationFlow_iff
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsNoReverseSubstationFlow grid y ↔ ∀ k ∈ grid.rootGens, 0 ≤ y.ac.pGen k := Iff.rfl

/-- Linear-conic operational constraint core of the PV hosting capacity problem, combining
`IsReactiveOperationalCore`, `IsPVHCActiveBalance`, `IsPVGenBounded`, and
`IsNoReverseSubstationFlow`. -/
def IsPVHCOperationalCore [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  IsReactiveOperationalCore grid.baseGrid y.ac ∧
    IsPVHCActiveBalance grid y ∧ IsPVGenBounded grid y ∧ IsNoReverseSubstationFlow grid y
lemma isPVHCOperationalCore_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCOperationalCore grid = fun y : PVHCState N G E ↦
      IsReactiveOperationalCore grid.baseGrid y.ac ∧
        IsPVHCActiveBalance grid y ∧ IsPVGenBounded grid y ∧ IsNoReverseSubstationFlow grid y := rfl
@[simp, grind =] lemma isPVHCOperationalCore_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsPVHCOperationalCore grid y ↔
      IsReactiveOperationalCore grid.baseGrid y.ac ∧
        IsPVHCActiveBalance grid y ∧ IsPVGenBounded grid y ∧ IsNoReverseSubstationFlow grid y :=
  Iff.rfl

/-- Set of `PVHCState` vectors satisfying `IsPVHCOperationalCore`. -/
def pvhcOperationalCoreSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) : Set (PVHCState N G E) := {y | IsPVHCOperationalCore grid y}
lemma pvhcOperationalCoreSet_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    pvhcOperationalCoreSet grid = {y | IsPVHCOperationalCore grid y} := rfl
@[simp, grind =] lemma mem_pvhcOperationalCoreSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    y ∈ pvhcOperationalCoreSet grid ↔ IsPVHCOperationalCore grid y := Iff.rfl

/-- Complete nonconvex AC feasibility predicate for the PV hosting capacity problem, combining
`IsPVHCOperationalCore` and `IsExactVoltageLift`. -/
def IsPVHCFeasible [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  IsPVHCOperationalCore grid y ∧ IsExactVoltageLift grid.baseGrid y.ac
lemma isPVHCFeasible_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCFeasible grid = fun y : PVHCState N G E ↦
      IsPVHCOperationalCore grid y ∧ IsExactVoltageLift grid.baseGrid y.ac := rfl
@[simp, grind =] lemma isPVHCFeasible_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsPVHCFeasible grid y ↔
      IsPVHCOperationalCore grid y ∧ IsExactVoltageLift grid.baseGrid y.ac := Iff.rfl

/-- Feasible region of the exact nonconvex PV hosting capacity problem. -/
def pvhcFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) : Set (PVHCState N G E) := {y | IsPVHCFeasible grid y}
lemma pvhcFeasibleSet_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    pvhcFeasibleSet grid = {y | IsPVHCFeasible grid y} := rfl
@[simp, grind =] lemma mem_pvhcFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    y ∈ pvhcFeasibleSet grid ↔ IsPVHCFeasible grid y := Iff.rfl

/-- Global optimality predicate for the nonconvex PV hosting capacity problem, minimizing
`pvhcObjective` across `pvhcFeasibleSet grid`. -/
def IsPVHCOptimal [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (yStar : PVHCState N G E) : Prop :=
  yStar ∈ pvhcFeasibleSet grid ∧
    ∀ y ∈ pvhcFeasibleSet grid, pvhcObjective yStar ≤ pvhcObjective y
lemma isPVHCOptimal_def [Fintype N] [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCOptimal grid = fun yStar : PVHCState N G E ↦
      yStar ∈ pvhcFeasibleSet grid ∧
        ∀ y ∈ pvhcFeasibleSet grid, pvhcObjective yStar ≤ pvhcObjective y := rfl
@[simp, grind =] lemma isPVHCOptimal_iff [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (yStar : PVHCState N G E) :
    IsPVHCOptimal grid yStar ↔
      yStar ∈ pvhcFeasibleSet grid ∧
        ∀ y ∈ pvhcFeasibleSet grid, pvhcObjective yStar ≤ pvhcObjective y := Iff.rfl

/-- Minimizing `pvhcObjective` on `pvhcFeasibleSet` is equivalent to maximizing
`totalPVHostingCapacity` on `pvhcFeasibleSet`. -/
theorem isPVHCOptimal_iff_max_hostingCapacity [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (yStar : PVHCState N G E) :
    IsPVHCOptimal grid yStar ↔
      yStar ∈ pvhcFeasibleSet grid ∧
        ∀ y ∈ pvhcFeasibleSet grid,
          totalPVHostingCapacity y ≤ totalPVHostingCapacity yStar := by
  rw [isPVHCOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [pvhcObjective_eq_neg_totalPVHostingCapacity, pvhcObjective_eq_neg_totalPVHostingCapacity,
    neg_le_neg_iff]

/-- Equivalence between `IsPVHCOptimal` and `IsLeast` on `pvhcObjective` image values. -/
theorem isPVHCOptimal_iff_isLeast [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (yStar : PVHCState N G E) :
    IsPVHCOptimal grid yStar ↔
      yStar ∈ pvhcFeasibleSet grid ∧
        IsLeast (pvhcObjective '' pvhcFeasibleSet grid) (pvhcObjective yStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨yStar, hfeas, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun y hy ↦ hlb ⟨y, hy, rfl⟩⟩

/-- **Hosting-capacity maximization equivalence**: `IsPVHCOptimal grid yStar` holds if and only if
`yStar` is feasible and `totalPVHostingCapacity yStar` is the greatest element of
`totalPVHostingCapacity '' pvhcFeasibleSet grid`. -/
theorem isPVHCOptimal_iff_isGreatest [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (yStar : PVHCState N G E) :
    IsPVHCOptimal grid yStar ↔
      yStar ∈ pvhcFeasibleSet grid ∧
        IsGreatest (totalPVHostingCapacity '' pvhcFeasibleSet grid)
          (totalPVHostingCapacity yStar) := by
  rw [isPVHCOptimal_iff_max_hostingCapacity]
  constructor
  · rintro ⟨hfeas, hmax⟩
    exact ⟨hfeas, ⟨yStar, hfeas, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
  · rintro ⟨hfeas, _, hub⟩
    exact ⟨hfeas, fun y hy ↦ hub ⟨y, hy, rfl⟩⟩

/-! ### 3. Convexity of Operational Core, Sign-Reversal Nonconvexity, and Compactness -/

/-- Convexity of the PV-augmented nodal active power balance hyperplane intersection. -/
theorem convex_pvhcActiveBalance [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    Convex ℝ {y : PVHCState N G E | IsPVHCActiveBalance grid y} := by
  intro x hx y hy a b _ _ hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PVHCState.add_ac, PVHCState.smul_ac, PVHCState.add_pPv, PVHCState.smul_pPv,
    ACState.add_pGen, ACState.smul_pGen, ACState.add_cDiag, ACState.smul_cDiag,
    ACState.add_pFr, ACState.smul_pFr, ACState.add_pTo, ACState.smul_pTo, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, nodalGenActive_add, nodalGenActive_smul,
    nodalBranchActiveOut_add, nodalBranchActiveOut_smul]
  calc
    a * nodalGenActive grid.baseGrid x.ac.pGen i +
        b * nodalGenActive grid.baseGrid y.ac.pGen i +
        (a * x.pPv i + b * y.pPv i) - grid.baseGrid.pDemand i -
        grid.baseGrid.gSh i * (a * x.ac.cDiag i + b * y.ac.cDiag i)
      = a * (nodalGenActive grid.baseGrid x.ac.pGen i + x.pPv i -
            grid.baseGrid.pDemand i - grid.baseGrid.gSh i * x.ac.cDiag i) +
          b * (nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
            grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i) +
          (a + b - 1) * grid.baseGrid.pDemand i := by ring
    _ = a * nodalBranchActiveOut grid.baseGrid x.ac.pFr x.ac.pTo i +
          b * nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i := by
        rw [hxi, hyi, hab]; ring

/-- Closedness of the PV-augmented nodal active power balance constraint set. -/
theorem isClosed_pvhcActiveBalance [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsClosed {y : PVHCState N G E | IsPVHCActiveBalance grid y} := by
  have hset : {y : PVHCState N G E | IsPVHCActiveBalance grid y} =
      ⋂ i : N, {y : PVHCState N G E |
        nodalGenActive grid.baseGrid y.ac.pGen i + y.pPv i -
          grid.baseGrid.pDemand i - grid.baseGrid.gSh i * y.ac.cDiag i =
        nodalBranchActiveOut grid.baseGrid y.ac.pFr y.ac.pTo i} := by ext y; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_eq ?_
    ((continuous_nodalBranchActiveOut grid.baseGrid i).comp PVHCState.continuous_ac)
  exact (((((continuous_nodalGenActive grid.baseGrid i).comp
    (ACState.continuous_pGen.comp PVHCState.continuous_ac)).add
    (PVHCState.continuous_pPv_apply i)).sub continuous_const).sub
    (continuous_const.mul ((ACState.continuous_cDiag_apply i).comp PVHCState.continuous_ac)))

/-- Convexity of the nodal PV active power injection box constraints. -/
theorem convex_pvGenBounded (grid : PVHCGrid N G E) :
    Convex ℝ {y : PVHCState N G E | IsPVGenBounded grid y} :=
  fun _ hx _ hy _ _ ha hb hab i ↦
    (convex_Icc (grid.pPvMin i) (grid.pPvMax i)) (hx i) (hy i) ha hb hab

/-- Closedness of the nodal PV active power injection box constraints. -/
theorem isClosed_pvGenBounded (grid : PVHCGrid N G E) :
    IsClosed {y : PVHCState N G E | IsPVGenBounded grid y} := by
  have hset : {y : PVHCState N G E | IsPVGenBounded grid y} =
      ⋂ i : N, (fun y : PVHCState N G E ↦ y.pPv i) ⁻¹'
        Set.Icc (grid.pPvMin i) (grid.pPvMax i) := by ext y; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PVHCState.continuous_pPv_apply i)

/-- Convexity of the substation non-reverse active flow constraint set. -/
theorem convex_noReverseSubstationFlow (grid : PVHCGrid N G E) :
    Convex ℝ {y : PVHCState N G E | IsNoReverseSubstationFlow grid y} := by
  intro x hx y hy a b ha hb _ k hk
  simp only [PVHCState.add_ac, PVHCState.smul_ac, ACState.add_pGen, ACState.smul_pGen,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k hk)) (mul_nonneg hb (hy k hk))

/-- Closedness of the substation non-reverse active flow constraint set. -/
theorem isClosed_noReverseSubstationFlow (grid : PVHCGrid N G E) :
    IsClosed {y : PVHCState N G E | IsNoReverseSubstationFlow grid y} := by
  have hset : {y : PVHCState N G E | IsNoReverseSubstationFlow grid y} =
      ⋂ k : G, ⋂ (_ : k ∈ grid.rootGens),
        {y : PVHCState N G E | 0 ≤ y.ac.pGen k} := by ext y; simp
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const
      ((ACState.continuous_pGen_apply k).comp PVHCState.continuous_ac)

/-- **Convexity of `pvhcOperationalCoreSet`**. -/
theorem convex_pvhcOperationalCoreSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    Convex ℝ (pvhcOperationalCoreSet grid) := by
  have hset : pvhcOperationalCoreSet grid =
      (PVHCState.acLM ⁻¹' reactiveOperationalCoreSet grid.baseGrid) ∩
      ({y : PVHCState N G E | IsPVHCActiveBalance grid y} ∩
      ({y : PVHCState N G E | IsPVGenBounded grid y} ∩
      {y : PVHCState N G E | IsNoReverseSubstationFlow grid y})) := by ext y; simp
  rw [hset]
  exact ((convex_reactiveOperationalCoreSet grid.baseGrid).linear_preimage PVHCState.acLM).inter
    ((convex_pvhcActiveBalance grid).inter
      ((convex_pvGenBounded grid).inter (convex_noReverseSubstationFlow grid)))

/-- **Closedness of `pvhcOperationalCoreSet`**. -/
theorem isClosed_pvhcOperationalCoreSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsClosed (pvhcOperationalCoreSet grid) := by
  have hset : pvhcOperationalCoreSet grid =
      (PVHCState.ac ⁻¹' reactiveOperationalCoreSet grid.baseGrid) ∩
      ({y : PVHCState N G E | IsPVHCActiveBalance grid y} ∩
      ({y : PVHCState N G E | IsPVGenBounded grid y} ∩
      {y : PVHCState N G E | IsNoReverseSubstationFlow grid y})) := by ext y; simp
  rw [hset]
  exact ((isClosed_reactiveOperationalCoreSet grid.baseGrid).preimage
      PVHCState.continuous_ac).inter
    ((isClosed_pvhcActiveBalance grid).inter
      ((isClosed_pvGenBounded grid).inter (isClosed_noReverseSubstationFlow grid)))

/-- Global nodal voltage sign-reversal involution on `PVHCState N G E`. -/
def pvhcNegateVoltages (y : PVHCState N G E) : PVHCState N G E :=
  ⟨negateVoltages y.ac, y.pPv⟩
lemma pvhcNegateVoltages_def :
    pvhcNegateVoltages (N := N) (G := G) (E := E) = fun y ↦ ⟨negateVoltages y.ac, y.pPv⟩ := rfl
@[simp, grind =] lemma pvhcNegateVoltages_ac (y : PVHCState N G E) :
    (pvhcNegateVoltages y).ac = negateVoltages y.ac := rfl
@[simp, grind =] lemma pvhcNegateVoltages_pPv (y : PVHCState N G E) :
    (pvhcNegateVoltages y).pPv = y.pPv := rfl

/-- Invariance of `pvhcFeasibleSet` under `pvhcNegateVoltages`. -/
theorem mem_pvhcFeasibleSet_pvhcNegateVoltages_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    pvhcNegateVoltages y ∈ pvhcFeasibleSet grid ↔ y ∈ pvhcFeasibleSet grid := by
  simp only [pvhcNegateVoltages, mem_pvhcFeasibleSet_iff, isPVHCFeasible_iff,
    isExactVoltageLift_negateVoltages_iff]
  rfl

/-- **Nonconvexity of `pvhcFeasibleSet`**: whenever `pvhcFeasibleSet grid` is nonempty and at least
one bus has `0 < grid.baseGrid.vMin i`, `pvhcFeasibleSet grid` is nonconvex. -/
theorem not_convex_pvhcFeasibleSet_of_pos_vMin [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (hne : (pvhcFeasibleSet grid).Nonempty)
    (hv : ∃ i : N, 0 < grid.baseGrid.vMin i) :
    ¬ Convex ℝ (pvhcFeasibleSet grid) := by
  intro hconv
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi⟩ := hv
  have hneg : pvhcNegateVoltages y ∈ pvhcFeasibleSet grid :=
    (mem_pvhcFeasibleSet_pvhcNegateVoltages_iff grid y).mpr hy
  have hmid : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • pvhcNegateVoltages y) ∈ pvhcFeasibleSet grid :=
    hconv hy hneg (by norm_num) (by norm_num) (by norm_num)
  have hdiag : (((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • pvhcNegateVoltages y).ac).cDiag i =
      (((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • pvhcNegateVoltages y).ac).vRe i ^ 2 +
        (((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • pvhcNegateVoltages y).ac).vIm i ^ 2 :=
    ((isExactVoltageLift_iff _ _).mp hmid.2).1 i
  simp only [pvhcNegateVoltages, PVHCState.add_ac, PVHCState.smul_ac, ACState.add_cDiag,
    ACState.smul_cDiag, ACState.add_vRe, ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm,
    negateVoltages_cDiag, negateVoltages_vRe, negateVoltages_vIm, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul] at hdiag
  have hvmag : grid.baseGrid.vMin i ^ 2 ≤ y.ac.cDiag i := by
    have hbc := (isBranchOperationalCore_iff _ _).mp
      ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2
    exact ((isVoltageMagBounded_iff _ _).mp hbc.2.2.1 i).1
  have hpos : 0 < grid.baseGrid.vMin i ^ 2 := sq_pos_of_pos hi
  linarith

/-- **Unconditional closedness of `pvhcFeasibleSet`**. -/
theorem isClosed_pvhcFeasibleSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsClosed (pvhcFeasibleSet grid) :=
  (isClosed_pvhcOperationalCoreSet grid).inter
    ((isClosed_exactVoltageLift grid.baseGrid).preimage PVHCState.continuous_ac)

/-- Coordinatewise absolute-value box containment from `a ^ 2 + b ^ 2 ≤ r ^ 2`. -/
lemma mem_Icc_neg_abs_of_sq_add_sq_le_pvhc {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    a ∈ Set.Icc (-|r|) |r| ∧ b ∈ Set.Icc (-|r|) |r| :=
  ⟨abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg b])),
   abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg a]))⟩

/-- Compactness of a coordinate product box on `PVHCState N G E` parameterized by branch lift
bounds `cBnd : E → ℝ`. -/
lemma isCompact_pvhcStateBox (grid : PVHCGrid N G E) (cBnd : E → ℝ) :
    IsCompact ((PVHCState.homeomorph N G E).symm ''
      (((ACState.homeomorph N G E).symm ''
        ((Set.univ.pi fun k : G ↦ Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k)) ×ˢ
        ((Set.univ.pi fun k : G ↦ Set.Icc (grid.baseGrid.qMin k) (grid.baseGrid.qMax k)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun i : N ↦ Set.Icc (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
        ((Set.univ.pi fun i : N ↦ Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i|) ×ˢ
          (Set.univ.pi fun i : N ↦
            Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i|)))))))))))) ×ˢ
        (Set.univ.pi fun i : N ↦ Set.Icc (grid.pPvMin i) (grid.pPvMax i)))) :=
  ((((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc))))))))))).image
    (ACState.homeomorph N G E).symm.continuous).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image
    (PVHCState.homeomorph N G E).symm.continuous

/-- Membership criterion in the compact `PVHCState` coordinate box from `IsPVHCOperationalCore`
plus branch lift and nodal voltage bounds. -/
lemma mem_pvhcStateBox_of_core [Fintype G] [Fintype E] {grid : PVHCGrid N G E}
    {cBnd : E → ℝ} {y : PVHCState N G E} (hcore : IsPVHCOperationalCore grid y)
    (hcs : ∀ e : E, y.ac.cBranch e ∈ Set.Icc (-cBnd e) (cBnd e) ∧
      y.ac.sBranch e ∈ Set.Icc (-cBnd e) (cBnd e))
    (hv : ∀ i : N, y.ac.vRe i ∈ Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i| ∧
      y.ac.vIm i ∈ Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i|) :
    y ∈ (PVHCState.homeomorph N G E).symm ''
      (((ACState.homeomorph N G E).symm ''
        ((Set.univ.pi fun k : G ↦ Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k)) ×ˢ
        ((Set.univ.pi fun k : G ↦ Set.Icc (grid.baseGrid.qMin k) (grid.baseGrid.qMax k)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.baseGrid.sMax e|) |grid.baseGrid.sMax e|) ×ˢ
        ((Set.univ.pi fun i : N ↦ Set.Icc (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
        ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
        ((Set.univ.pi fun i : N ↦ Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i|) ×ˢ
          (Set.univ.pi fun i : N ↦
            Set.Icc (-|grid.baseGrid.vMax i|) |grid.baseGrid.vMax i|)))))))))))) ×ˢ
        (Set.univ.pi fun i : N ↦ Set.Icc (grid.pPvMin i) (grid.pPvMax i))) := by
  refine ⟨PVHCState.homeomorph N G E y, ⟨?_, fun i _ ↦ hcore.2.2.1 i⟩,
    (PVHCState.homeomorph N G E).symm_apply_apply y⟩
  refine ⟨ACState.homeomorph N G E y.ac, ?_, (ACState.homeomorph N G E).symm_apply_apply y.ac⟩
  have hbc :=
    (isBranchOperationalCore_iff _ _).mp ((isReactiveOperationalCore_iff _ _).mp hcore.1).2
  have htherm := (isThermalBounded_iff _ _).mp hbc.2.1
  have hvmag := (isVoltageMagBounded_iff _ _).mp hbc.2.2.1
  have hpgen := (isActiveGenBounded_iff _ _).mp hbc.2.2.2.1
  have hqgen := (isReactiveGenBounded_iff _ _).mp hbc.2.2.2.2
  exact ⟨fun k _ ↦ hpgen k, fun k _ ↦ hqgen k,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (htherm e).1).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (htherm e).1).2,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (htherm e).2).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (htherm e).2).2,
    fun i _ ↦ hvmag i,
    fun e _ ↦ (hcs e).1, fun e _ ↦ (hcs e).2, fun i _ ↦ (hv i).1, fun i _ ↦ (hv i).2⟩

/-- **Unconditional compactness of `pvhcFeasibleSet`**: thermal, voltage-magnitude, generation,
PV-injection, and exact lifting constraints bound every coordinate in a compact product box. -/
theorem isCompact_pvhcFeasibleSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsCompact (pvhcFeasibleSet grid) := by
  let bg := grid.baseGrid
  let cBnd : E → ℝ := fun e ↦ |bg.vMax (bg.busFrom e) * bg.vMax (bg.busTo e)|
  refine (isCompact_pvhcStateBox grid cBnd).of_isClosed_subset (isClosed_pvhcFeasibleSet grid)
    fun y hy ↦ mem_pvhcStateBox_of_core hy.1 (fun e ↦ ?_) fun i ↦ ?_
  · refine mem_Icc_neg_abs_of_sq_add_sq_le_pvhc ?_
    rw [cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hy.2 e]
    have hvmag := ((isBranchOperationalCore_iff _ _).mp
      ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2).2.2.1
    have hc2 := cDiag_nonneg_of_isDiagVoltageLift ((isExactVoltageLift_iff _ _).mp hy.2).1
      (bg.busTo e)
    have hmul := mul_le_mul (hvmag (bg.busFrom e)).2 (hvmag (bg.busTo e)).2 hc2 (sq_nonneg _)
    have hcb : cBnd e ^ 2 = bg.vMax (bg.busFrom e) ^ 2 * bg.vMax (bg.busTo e) ^ 2 := by
      dsimp only [cBnd]; rw [sq_abs, mul_pow]
    linarith [hmul, hcb]
  · have hvmag := ((isBranchOperationalCore_iff _ _).mp
      ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2).2.2.1 i
    have hdiag := ((isExactVoltageLift_iff _ _).mp hy.2).1 i
    exact mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (by linarith [hdiag, hvmag.2])

/-- **Global attainment of the exact PV hosting capacity problem**: whenever `pvhcFeasibleSet grid`
is nonempty, an optimal operating state `IsPVHCOptimal grid yStar` exists unconditionally. -/
theorem exists_isPVHCOptimal_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (hne : (pvhcFeasibleSet grid).Nonempty) :
    ∃ yStar : PVHCState N G E, IsPVHCOptimal grid yStar := by
  obtain ⟨yStar, hyStar, hmin⟩ :=
    (isCompact_pvhcFeasibleSet grid).exists_isMinOn hne continuous_pvhcObjective.continuousOn
  exact ⟨yStar, hyStar, fun y hy ↦ hmin hy⟩

/-- **Global attainment of maximum total PV hosting capacity**: whenever `pvhcFeasibleSet grid` is
nonempty, there exists a feasible state achieving the global maximum of `totalPVHostingCapacity`. -/
theorem exists_max_totalPVHostingCapacity_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (hne : (pvhcFeasibleSet grid).Nonempty) :
    ∃ yStar ∈ pvhcFeasibleSet grid,
      ∀ y ∈ pvhcFeasibleSet grid, totalPVHostingCapacity y ≤ totalPVHostingCapacity yStar := by
  obtain ⟨yStar, hOpt⟩ := exists_isPVHCOptimal_of_nonempty hne
  rw [isPVHCOptimal_iff_max_hostingCapacity] at hOpt
  exact ⟨yStar, hOpt.1, hOpt.2⟩

end NonconvexPVHC

end Papers.arxiv_2501_05623
