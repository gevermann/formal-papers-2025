module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sewer Network Topology, Continuous-Time Hydraulics, and Biochemical Mass Balance

This module formalizes the continuous-time wastewater network topology, hydraulic volume balance,
combined sewer overflow (CSO) discharge relation, and perfectly mixed tank biochemical
mass-balance differential equations for interconnected treatment plants, real storage tanks, and
virtual storage pipes.

## Main declarations

* `Papers.arxiv_2510_03918.SewerNetwork`: directed tank-and-pipe network partitioned into
  treatment plants, real tanks (with diversion gates), and virtual tanks, equipped with capacity,
  operating-volume, flow-rate, and passive storage-discharge bounds.
* `Papers.arxiv_2510_03918.SewerNetwork.nonPlantTanks`: the finite set of dynamic storage tanks
  `\mathcal{S} \setminus \mathcal{T}`, proved equal to `\mathcal{R} \cup \mathcal{V}`.
* `Papers.arxiv_2510_03918.sampleThreeTankNetwork`: concrete three-tank sewer network with one
  virtual tank, one real diversion-gate tank, one treatment plant, one uncontrolled pipe, and one
  actuated pipe.
* `Papers.arxiv_2510_03918.totalInflow`, `Papers.arxiv_2510_03918.totalOutflow`: total tank
  inflow and outflow rates combining external influent/effluent, flooding, and pipe flows.
* `Papers.arxiv_2510_03918.IsPipeSupported`, `Papers.arxiv_2510_03918.IsFloodSupported`,
  `Papers.arxiv_2510_03918.IsPlantFlowAdmissible`: network support constraints on pipe flows,
  virtual-tank flooding, and treatment-plant boundary flows.
* `Papers.arxiv_2510_03918.HasVolumeDynamicsOn`, `Papers.arxiv_2510_03918.IsVolumeBounded`:
  continuous-time volume conservation differential equations and capacity bounds on non-plant
  tanks.
* `Papers.arxiv_2510_03918.csoRate`, `Papers.arxiv_2510_03918.HasPlantCSOBalance`: exact
  piecewise-linear combined-sewer-overflow rate `\max(\tilde{Q}_i^{\mathrm{in}} - Q_i^{\max}, 0)`
  and plant effluent balance `\tilde{Q}_i^{\mathrm{in}} - Q_i^{\mathrm{CSO}} = Q_i^{\mathrm{out}}`.
* `Papers.arxiv_2510_03918.not_convex_csoEqualityGraph`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_csoEpigraph`,
  `Papers.arxiv_2510_03918.convex_csoEpigraph`: nonconvexity of the exact CSO equality graph
  versus polyhedrality and convexity of its linear epigraph relaxation.
* `Papers.arxiv_2510_03918.plantInletConc`: flow-weighted treatment-plant inlet concentration
  vector, with nonnegativity and upper-bound preservation theorems.
* `Papers.arxiv_2510_03918.HasNonPlantMassDynamicsOn`,
  `Papers.arxiv_2510_03918.hasDerivAt_tankMass_iff_advective`: non-plant substrate/biomass mass
  balance and its product-rule equivalence with advective concentration mixing.
* `Papers.arxiv_2510_03918.HasPlantConcDynamicsOn`,
  `Papers.arxiv_2510_03918.hasDerivAt_plantMass_of_cso_zero`: constant-volume treatment-plant
  reaction-advection concentration dynamics and implied plant mass balance in the absence of CSO.
* `Papers.arxiv_2510_03918.hasDerivAt_total_network_mass_eq_zero_of_closed`: global conservation
  of total network substrate/biomass mass in a closed, non-reacting sewer network without CSO.

## Source correspondence

* `\label{sec:modeling}`, `\label{sec:sewer}`: `SewerNetwork`, `SewerNetwork.nonPlantTanks`,
  `totalInflow`, `totalOutflow`, `IsPipeSupported`, `IsFloodSupported`, `IsPlantFlowAdmissible`,
  `IsVolumeBounded`, `csoRate`, `HasPlantCSOBalance`, `not_convex_csoEqualityGraph`,
  `isConvexPolyhedron_csoEpigraph`, `convex_csoEpigraph`.
* `\label{dynamics}`, `\label{dVdt}`: `HasVolumeDynamicsOn`, `sum_totalInflow_sub_totalOutflow`.
* `\label{sec:bio}`, `\label{dynscalarV}`: `HasNonPlantMassDynamicsOn`,
  `hasDerivAt_tankMass_iff_advective`.
* `\label{eq:xiin}`: `plantInletConc`, `plantInletConc_nonneg`, `plantInletConc_le_bound`.
* `\label{dynscalarP}`: `HasPlantConcDynamicsOn`, `hasDerivAt_plantMass_of_cso_zero`,
  `hasDerivAt_total_network_mass_eq_zero_of_closed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

open scoped Matrix

/-! ### Sewer Network Topology and Tank Partition -/

/-- A wastewater sewer and treatment network on a finite tank set `S`, partitioned into treatment
plants `\mathcal{T}`, real storage tanks `\mathcal{R}` (containing diversion gates `\mathcal{J}`),
and virtual storage tanks `\mathcal{V}`, interconnected by directed pipes `\mathcal{P}` containing
disjoint subsets of actuated pipes `\mathcal{A}` and uncontrolled pipes `\mathcal{U}`. -/
@[ext]
structure SewerNetwork (S : Type*) [Fintype S] [DecidableEq S] where
  /-- Treatment plants `\mathcal{T} \subseteq \mathcal{S}`. -/
  plants : Finset S
  /-- Real storage tanks `\mathcal{R} \subseteq \mathcal{S}`. -/
  realTanks : Finset S
  /-- Virtual storage tanks (long storage pipes) `\mathcal{V} \subseteq \mathcal{S}`. -/
  virtualTanks : Finset S
  /-- Treatment plants and real tanks are disjoint. -/
  plants_disjoint_real : Disjoint plants realTanks
  /-- Treatment plants and virtual tanks are disjoint. -/
  plants_disjoint_virtual : Disjoint plants virtualTanks
  /-- Real tanks and virtual tanks are disjoint. -/
  real_disjoint_virtual : Disjoint realTanks virtualTanks
  /-- Every tank in `S` is a treatment plant, real tank, or virtual tank. -/
  tanks_cover : plants ∪ realTanks ∪ virtualTanks = Finset.univ
  /-- Real tanks equipped with diversion gates `\mathcal{J} \subseteq \mathcal{R}`. -/
  diversionGates : Finset S
  /-- Every diversion gate lies in the set of real tanks. -/
  diversionGates_subset : diversionGates ⊆ realTanks
  /-- Directed pipes `\mathcal{P} \subseteq \mathcal{S} \times \mathcal{S}` carrying flow between
  tanks. -/
  pipes : Finset (S × S)
  /-- Actuated pipes `\mathcal{A} \subseteq \mathcal{P}` controlled by pumps or gates. -/
  actuators : Finset (S × S)
  /-- Uncontrolled pipes `\mathcal{U} \subseteq \mathcal{P}` driven by passive storage discharge. -/
  uncontrolled : Finset (S × S)
  /-- Every actuator belongs to the pipe set. -/
  actuators_subset : actuators ⊆ pipes
  /-- Every uncontrolled pipe belongs to the pipe set. -/
  uncontrolled_subset : uncontrolled ⊆ pipes
  /-- Actuated pipes and uncontrolled pipes are disjoint. -/
  actuators_disjoint_uncontrolled : Disjoint actuators uncontrolled
  /-- Maximum wastewater storage volume `V_i^{\max}` of tank `i`. -/
  volMax : S → ℝ
  /-- Maximum storage volumes are nonnegative. -/
  volMax_nonneg : ∀ i, 0 ≤ volMax i
  /-- Constant operating wastewater volume `\bar{V}_i` of treatment plant `i`. -/
  plantVol : S → ℝ
  /-- Every treatment plant has strictly positive constant operating volume. -/
  plantVol_pos : ∀ i ∈ plants, 0 < plantVol i
  /-- Minimum effluent flow rate `Q_i^{\min}` of treatment plant `i`. -/
  plantFlowMin : S → ℝ
  /-- Maximum treatment flow rate `Q_i^{\max}` of treatment plant `i` before CSO occurs. -/
  plantFlowMax : S → ℝ
  /-- Treatment-plant flow bounds satisfy `0 ≤ Q_i^{\min} ≤ Q_i^{\max}` on `\mathcal{T}`. -/
  plantFlow_bounds : ∀ i ∈ plants, 0 ≤ plantFlowMin i ∧ plantFlowMin i ≤ plantFlowMax i
  /-- Minimum flow rate `Q_{ij}^{\min}` through directed pipe `(i, j)`. -/
  pipeFlowMin : S × S → ℝ
  /-- Maximum flow rate `Q_{ij}^{\max}` through directed pipe `(i, j)`. -/
  pipeFlowMax : S × S → ℝ
  /-- Pipe flow bounds satisfy `0 ≤ Q_{ij}^{\min} ≤ Q_{ij}^{\max}` on `\mathcal{P}`. -/
  pipeFlow_bounds : ∀ e ∈ pipes, 0 ≤ pipeFlowMin e ∧ pipeFlowMin e ≤ pipeFlowMax e
  /-- Linear passive storage-discharge coefficient `\beta_i` of tank `i`. -/
  betaCoeff : S → ℝ
  /-- Passive storage-discharge coefficients are nonnegative. -/
  betaCoeff_nonneg : ∀ i, 0 ≤ betaCoeff i

namespace SewerNetwork

section Partition

variable {S : Type*} [Fintype S] [DecidableEq S] (net : SewerNetwork S)

/-- Dynamic non-plant storage tanks `\mathcal{S} \setminus \mathcal{T}`. -/
def nonPlantTanks : Finset S :=
  Finset.univ \ net.plants

/-- Unfolding equation for `SewerNetwork.nonPlantTanks`. -/
theorem nonPlantTanks_def : net.nonPlantTanks = Finset.univ \ net.plants :=
  rfl

@[simp, grind =]
theorem mem_nonPlantTanks {net : SewerNetwork S} {i : S} :
    i ∈ net.nonPlantTanks ↔ i ∉ net.plants := by
  simp [nonPlantTanks]

/-- The non-plant tanks `\mathcal{S} \setminus \mathcal{T}` coincide with the union
`\mathcal{R} \cup \mathcal{V}` of real and virtual tanks. -/
theorem nonPlantTanks_eq_real_union_virtual :
    net.nonPlantTanks = net.realTanks ∪ net.virtualTanks := by
  ext i
  have hcov : i ∈ net.plants ∪ net.realTanks ∪ net.virtualTanks := by
    rw [net.tanks_cover]
    exact Finset.mem_univ i
  simp only [mem_nonPlantTanks, Finset.mem_union] at hcov ⊢
  constructor
  · intro hi
    rcases hcov with (hp | hr) | hv
    · exact False.elim (hi hp)
    · exact Or.inl hr
    · exact Or.inr hv
  · rintro (hr | hv) hp
    · exact Finset.disjoint_left.mp net.plants_disjoint_real hp hr
    · exact Finset.disjoint_left.mp net.plants_disjoint_virtual hp hv

@[simp]
theorem nonPlant_disjoint_plants {net : SewerNetwork S} :
    Disjoint net.nonPlantTanks net.plants := by
  rw [Finset.disjoint_left]
  intro i hi
  exact mem_nonPlantTanks.mp hi

@[simp]
theorem plants_disjoint_nonPlant {net : SewerNetwork S} :
    Disjoint net.plants net.nonPlantTanks :=
  nonPlant_disjoint_plants.symm

@[simp]
theorem nonPlantTanks_union_plants {net : SewerNetwork S} :
    net.nonPlantTanks ∪ net.plants = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_nonPlantTanks, Finset.mem_univ, iff_true]
  exact em (i ∈ net.plants) |>.symm

@[simp]
theorem plants_union_nonPlantTanks {net : SewerNetwork S} :
    net.plants ∪ net.nonPlantTanks = Finset.univ := by
  rw [Finset.union_comm, nonPlantTanks_union_plants]

/-- Every real tank is a non-plant tank. -/
theorem realTanks_subset_nonPlantTanks : net.realTanks ⊆ net.nonPlantTanks := by
  rw [nonPlantTanks_eq_real_union_virtual]
  exact Finset.subset_union_left

/-- Every virtual tank is a non-plant tank. -/
theorem virtualTanks_subset_nonPlantTanks : net.virtualTanks ⊆ net.nonPlantTanks := by
  rw [nonPlantTanks_eq_real_union_virtual]
  exact Finset.subset_union_right

/-- Every diversion-gate tank is a non-plant tank. -/
theorem diversionGates_subset_nonPlantTanks : net.diversionGates ⊆ net.nonPlantTanks :=
  net.diversionGates_subset.trans net.realTanks_subset_nonPlantTanks

/-- The operating volume `\bar{V}_i` of a treatment plant `i \in \mathcal{T}` is nonzero. -/
theorem plantVol_ne_zero {net : SewerNetwork S} {i : S} (hi : i ∈ net.plants) :
    net.plantVol i ≠ 0 :=
  (net.plantVol_pos i hi).ne'

/-- Minimum treatment-plant flow rate is nonnegative on `\mathcal{T}`. -/
theorem plantFlowMin_nonneg {net : SewerNetwork S} {i : S} (hi : i ∈ net.plants) :
    0 ≤ net.plantFlowMin i :=
  (net.plantFlow_bounds i hi).1

/-- Minimum treatment-plant flow rate does not exceed maximum treatment-plant flow rate on
`\mathcal{T}`. -/
theorem plantFlowMin_le_plantFlowMax {net : SewerNetwork S} {i : S} (hi : i ∈ net.plants) :
    net.plantFlowMin i ≤ net.plantFlowMax i :=
  (net.plantFlow_bounds i hi).2

/-- Maximum treatment-plant flow rate is nonnegative on `\mathcal{T}`. -/
theorem plantFlowMax_nonneg {net : SewerNetwork S} {i : S} (hi : i ∈ net.plants) :
    0 ≤ net.plantFlowMax i :=
  (net.plantFlowMin_nonneg hi).trans (net.plantFlowMin_le_plantFlowMax hi)

/-- Minimum pipe flow rate is nonnegative on `\mathcal{P}`. -/
theorem pipeFlowMin_nonneg {net : SewerNetwork S} {e : S × S} (he : e ∈ net.pipes) :
    0 ≤ net.pipeFlowMin e :=
  (net.pipeFlow_bounds e he).1

/-- Minimum pipe flow rate does not exceed maximum pipe flow rate on `\mathcal{P}`. -/
theorem pipeFlowMin_le_pipeFlowMax {net : SewerNetwork S} {e : S × S} (he : e ∈ net.pipes) :
    net.pipeFlowMin e ≤ net.pipeFlowMax e :=
  (net.pipeFlow_bounds e he).2

/-- Maximum pipe flow rate is nonnegative on `\mathcal{P}`. -/
theorem pipeFlowMax_nonneg {net : SewerNetwork S} {e : S × S} (he : e ∈ net.pipes) :
    0 ≤ net.pipeFlowMax e :=
  (net.pipeFlowMin_nonneg he).trans (net.pipeFlowMin_le_pipeFlowMax he)

/-- Partition of a sum over all tanks into sums over non-plant tanks and treatment plants. -/
theorem sum_univ_eq_sum_nonPlantTanks_add_sum_plants {M : Type*} [AddCommMonoid M]
    (f : S → M) :
    ∑ i, f i = (∑ i ∈ net.nonPlantTanks, f i) + ∑ i ∈ net.plants, f i := by
  rw [← Finset.sum_union nonPlant_disjoint_plants, nonPlantTanks_union_plants]

end Partition

end SewerNetwork

export SewerNetwork (nonPlantTanks nonPlantTanks_def mem_nonPlantTanks
  nonPlantTanks_eq_real_union_virtual nonPlant_disjoint_plants)

/-- Concrete three-tank sewer network on `Fin 3` consisting of virtual tank `0`, real
diversion-gate tank `1`, treatment plant `2`, uncontrolled pipe `(0, 1)`, and actuated pipe
`(1, 2)`. -/
noncomputable def sampleThreeTankNetwork : SewerNetwork (Fin 3) where
  plants := {2}
  realTanks := {1}
  virtualTanks := {0}
  plants_disjoint_real := by decide
  plants_disjoint_virtual := by decide
  real_disjoint_virtual := by decide
  tanks_cover := by decide
  diversionGates := {1}
  diversionGates_subset := by decide
  pipes := {(0, 1), (1, 2)}
  actuators := {(1, 2)}
  uncontrolled := {(0, 1)}
  actuators_subset := by decide
  uncontrolled_subset := by decide
  actuators_disjoint_uncontrolled := by decide
  volMax := fun i ↦ if i = 0 then 100 else if i = 1 then 200 else 0
  volMax_nonneg := fun i ↦ by fin_cases i <;> norm_num
  plantVol := fun _ ↦ 500
  plantVol_pos := fun _ _ ↦ by norm_num
  plantFlowMin := fun _ ↦ 10
  plantFlowMax := fun _ ↦ 50
  plantFlow_bounds := fun _ _ ↦ by constructor <;> norm_num
  pipeFlowMin := fun _ ↦ 0
  pipeFlowMax := fun _ ↦ 40
  pipeFlow_bounds := fun _ _ ↦ by constructor <;> norm_num
  betaCoeff := fun i ↦ if i = 0 then 1 / 2 else 0
  betaCoeff_nonneg := fun i ↦ by fin_cases i <;> norm_num

@[simp]
theorem sampleThreeTankNetwork_plants : sampleThreeTankNetwork.plants = {2} :=
  rfl

@[simp]
theorem sampleThreeTankNetwork_realTanks : sampleThreeTankNetwork.realTanks = {1} :=
  rfl

@[simp]
theorem sampleThreeTankNetwork_virtualTanks : sampleThreeTankNetwork.virtualTanks = {0} :=
  rfl

/-- The dynamic non-plant tanks of `sampleThreeTankNetwork` are virtual tank `0` and real tank
`1`. -/
theorem sampleThreeTankNetwork_nonPlantTanks :
    sampleThreeTankNetwork.nonPlantTanks = {0, 1} := by
  decide

/-! ### Total Hydraulic Flows and Network Support Constraints -/

section Flows

variable {S : Type*} [Fintype S]

/-- Total wastewater inflow rate `\tilde{Q}_i^{\mathrm{in}} = Q_i^{\mathrm{in}} + \sum_k Q_{ki}`
into tank `i`. -/
def totalInflow (qIn : S → ℝ) (qPipe : S × S → ℝ) (i : S) : ℝ :=
  qIn i + ∑ k, qPipe (k, i)

/-- Unfolding equation for `totalInflow`. -/
theorem totalInflow_def (qIn : S → ℝ) (qPipe : S × S → ℝ) (i : S) :
    totalInflow qIn qPipe i = qIn i + ∑ k, qPipe (k, i) :=
  rfl

@[simp, grind =]
theorem totalInflow_zero_left (qPipe : S × S → ℝ) (i : S) :
    totalInflow 0 qPipe i = ∑ k, qPipe (k, i) := by
  simp [totalInflow]

@[simp, grind =]
theorem totalInflow_zero_right (qIn : S → ℝ) (i : S) :
    totalInflow qIn 0 i = qIn i := by
  simp [totalInflow]

/-- Total wastewater outflow rate
`\tilde{Q}_i^{\mathrm{out}} = Q_i^{\mathrm{F}} + Q_i^{\mathrm{out}} + \sum_k Q_{ik}`
out of tank `i`. -/
def totalOutflow (qF qOut : S → ℝ) (qPipe : S × S → ℝ) (i : S) : ℝ :=
  qF i + qOut i + ∑ k, qPipe (i, k)

/-- Unfolding equation for `totalOutflow`. -/
theorem totalOutflow_def (qF qOut : S → ℝ) (qPipe : S × S → ℝ) (i : S) :
    totalOutflow qF qOut qPipe i = qF i + qOut i + ∑ k, qPipe (i, k) :=
  rfl

@[simp, grind =]
theorem totalOutflow_zero_pipes (qF qOut : S → ℝ) (i : S) :
    totalOutflow qF qOut 0 i = qF i + qOut i := by
  simp [totalOutflow]

@[simp, grind =]
theorem totalOutflow_zero_flood (qOut : S → ℝ) (qPipe : S × S → ℝ) (i : S) :
    totalOutflow 0 qOut qPipe i = qOut i + ∑ k, qPipe (i, k) := by
  simp [totalOutflow]

/-- Internal pipe flows cancel when summing net tank inflow `\tilde{Q}_i^{\mathrm{in}} -
\tilde{Q}_i^{\mathrm{out}}` across all tanks `i \in \mathcal{S}`, leaving only external influent,
flooding, and effluent rates. -/
theorem sum_totalInflow_sub_totalOutflow (qIn qF qOut : S → ℝ) (qPipe : S × S → ℝ) :
    ∑ i, (totalInflow qIn qPipe i - totalOutflow qF qOut qPipe i) =
      ∑ i, (qIn i - qF i - qOut i) := by
  have hcomm : ∑ i, ∑ k, qPipe (k, i) = ∑ i, ∑ k, qPipe (i, k) := Finset.sum_comm
  have hpipe : ∑ i, ((∑ k, qPipe (k, i)) - ∑ k, qPipe (i, k)) = 0 := by
    rw [Finset.sum_sub_distrib, hcomm, sub_self]
  calc
    ∑ i, (totalInflow qIn qPipe i - totalOutflow qF qOut qPipe i)
        = ∑ i, ((qIn i - qF i - qOut i) + ((∑ k, qPipe (k, i)) - ∑ k, qPipe (i, k))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [totalInflow, totalOutflow]
          ring
    _ = (∑ i, (qIn i - qF i - qOut i)) +
          ∑ i, ((∑ k, qPipe (k, i)) - ∑ k, qPipe (i, k)) := Finset.sum_add_distrib
    _ = ∑ i, (qIn i - qF i - qOut i) := by rw [hpipe, add_zero]

end Flows

section NetworkSupport

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A pipe flow assignment `qPipe` is supported on the directed pipe set `\mathcal{P}` when flow
vanishes on every non-pipe pair `e \notin \mathcal{P}`. -/
def IsPipeSupported (net : SewerNetwork S) (qPipe : S × S → ℝ) : Prop :=
  ∀ e, e ∉ net.pipes → qPipe e = 0

/-- Unfolding characterization of `IsPipeSupported`. -/
theorem isPipeSupported_def (net : SewerNetwork S) (qPipe : S × S → ℝ) :
    IsPipeSupported net qPipe ↔ ∀ e, e ∉ net.pipes → qPipe e = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPipeSupported_iff {net : SewerNetwork S} {qPipe : S × S → ℝ} :
    IsPipeSupported net qPipe ↔ ∀ e, e ∉ net.pipes → qPipe e = 0 :=
  Iff.rfl

/-- A flood flow assignment `qF` is supported on virtual tanks `\mathcal{V}` when `Q_i^{\mathrm{F}}
= 0` for every tank `i \notin \mathcal{V}`. -/
def IsFloodSupported (net : SewerNetwork S) (qF : S → ℝ) : Prop :=
  ∀ i, i ∉ net.virtualTanks → qF i = 0

/-- Unfolding characterization of `IsFloodSupported`. -/
theorem isFloodSupported_def (net : SewerNetwork S) (qF : S → ℝ) :
    IsFloodSupported net qF ↔ ∀ i, i ∉ net.virtualTanks → qF i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isFloodSupported_iff {net : SewerNetwork S} {qF : S → ℝ} :
    IsFloodSupported net qF ↔ ∀ i, i ∉ net.virtualTanks → qF i = 0 :=
  Iff.rfl

/-- Treatment-plant boundary flow admissibility: each treatment plant `i \in \mathcal{T}` receives
no direct external influent (`Q_i^{\mathrm{in}} = 0`), does not flood (`Q_i^{\mathrm{F}} = 0`),
and sends no pipe flow back into the tank network (`Q_{ik} = 0` for all `k`). -/
def IsPlantFlowAdmissible (net : SewerNetwork S) (qIn qF : S → ℝ) (qPipe : S × S → ℝ) : Prop :=
  ∀ i ∈ net.plants, qIn i = 0 ∧ qF i = 0 ∧ ∀ k, qPipe (i, k) = 0

/-- Unfolding characterization of `IsPlantFlowAdmissible`. -/
theorem isPlantFlowAdmissible_def (net : SewerNetwork S) (qIn qF : S → ℝ) (qPipe : S × S → ℝ) :
    IsPlantFlowAdmissible net qIn qF qPipe ↔
      ∀ i ∈ net.plants, qIn i = 0 ∧ qF i = 0 ∧ ∀ k, qPipe (i, k) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPlantFlowAdmissible_iff {net : SewerNetwork S} {qIn qF : S → ℝ} {qPipe : S × S → ℝ} :
    IsPlantFlowAdmissible net qIn qF qPipe ↔
      ∀ i ∈ net.plants, qIn i = 0 ∧ qF i = 0 ∧ ∀ k, qPipe (i, k) = 0 :=
  Iff.rfl

/-- Under `IsPlantFlowAdmissible`, the total inflow `\tilde{Q}_i^{\mathrm{in}}` into a treatment
plant `i \in \mathcal{T}` equals the sum of incoming pipe flows `\sum_k Q_{ki}`. -/
theorem totalInflow_eq_of_mem_plants {net : SewerNetwork S} {qIn qF : S → ℝ}
    {qPipe : S × S → ℝ} (hAdm : IsPlantFlowAdmissible net qIn qF qPipe) {i : S}
    (hi : i ∈ net.plants) :
    totalInflow qIn qPipe i = ∑ k, qPipe (k, i) := by
  rcases hAdm i hi with ⟨hqIn, _, _⟩
  simp [totalInflow, hqIn]

/-- Under `IsPlantFlowAdmissible`, the total outflow `\tilde{Q}_i^{\mathrm{out}}` from a treatment
plant `i \in \mathcal{T}` reduces to its single effluent flow rate `Q_i^{\mathrm{out}}`. -/
theorem totalOutflow_eq_of_mem_plants {net : SewerNetwork S} {qIn qF qOut : S → ℝ}
    {qPipe : S × S → ℝ} (hAdm : IsPlantFlowAdmissible net qIn qF qPipe) {i : S}
    (hi : i ∈ net.plants) :
    totalOutflow qF qOut qPipe i = qOut i := by
  rcases hAdm i hi with ⟨_, hqF, hqPipe⟩
  simp [totalOutflow, hqF, hqPipe]

end NetworkSupport

/-! ### Continuous-Time Volume Dynamics and Combined Sewer Overflow (CSO) -/

section VolumeDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time volume conservation `dV_i / dt = \tilde{Q}_i^{\mathrm{in}} -
\tilde{Q}_i^{\mathrm{out}}` on a time domain `s` for all dynamic non-plant tanks
`i \notin \mathcal{T}`. -/
def HasVolumeDynamicsOn (net : SewerNetwork S) (V : ℝ → S → ℝ) (qIn qF qOut : ℝ → S → ℝ)
    (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) : Prop :=
  ∀ i ∉ net.plants, ∀ t ∈ s,
    HasDerivAt (fun τ ↦ V τ i)
      (totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) t

/-- Unfolding characterization of `HasVolumeDynamicsOn`. -/
theorem hasVolumeDynamicsOn_def (net : SewerNetwork S) (V : ℝ → S → ℝ)
    (qIn qF qOut : ℝ → S → ℝ) (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) :
    HasVolumeDynamicsOn net V qIn qF qOut qPipe s ↔
      ∀ i ∉ net.plants, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ V τ i)
          (totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) t :=
  Iff.rfl

@[simp, grind =]
theorem hasVolumeDynamicsOn_iff {net : SewerNetwork S} {V : ℝ → S → ℝ}
    {qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ} :
    HasVolumeDynamicsOn net V qIn qF qOut qPipe s ↔
      ∀ i ∉ net.plants, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ V τ i)
          (totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) t :=
  Iff.rfl

/-- Non-plant wastewater volume capacity bounds `0 ≤ V_i ≤ V_i^{\max}` for all
`i \notin \mathcal{T}`. -/
def IsVolumeBounded (net : SewerNetwork S) (V : S → ℝ) : Prop :=
  ∀ i ∉ net.plants, 0 ≤ V i ∧ V i ≤ net.volMax i

/-- Unfolding characterization of `IsVolumeBounded`. -/
theorem isVolumeBounded_def (net : SewerNetwork S) (V : S → ℝ) :
    IsVolumeBounded net V ↔ ∀ i ∉ net.plants, 0 ≤ V i ∧ V i ≤ net.volMax i :=
  Iff.rfl

@[simp, grind =]
theorem isVolumeBounded_iff {net : SewerNetwork S} {V : S → ℝ} :
    IsVolumeBounded net V ↔ ∀ i ∉ net.plants, 0 ≤ V i ∧ V i ≤ net.volMax i :=
  Iff.rfl

end VolumeDynamics

section CSODynamics

/-- Combined sewer overflow rate `Q_i^{\mathrm{CSO}} = \max(\tilde{Q}_i^{\mathrm{in}} -
Q_i^{\max}, 0)` at a treatment plant with total inflow `qInTilde` and capacity `qMax`. -/
def csoRate (qInTilde qMax : ℝ) : ℝ :=
  max (qInTilde - qMax) 0

/-- Unfolding equation for `csoRate`. -/
theorem csoRate_def (qInTilde qMax : ℝ) :
    csoRate qInTilde qMax = max (qInTilde - qMax) 0 :=
  rfl

/-- Combined sewer overflow rate is always nonnegative. -/
theorem csoRate_nonneg (qInTilde qMax : ℝ) : 0 ≤ csoRate qInTilde qMax :=
  le_max_right _ _

@[simp, grind =]
theorem csoRate_eq_zero_iff {qInTilde qMax : ℝ} :
    csoRate qInTilde qMax = 0 ↔ qInTilde ≤ qMax := by
  simp [csoRate]

@[simp, grind =]
theorem csoRate_pos_iff {qInTilde qMax : ℝ} :
    0 < csoRate qInTilde qMax ↔ qMax < qInTilde := by
  simp [csoRate, sub_pos]

/-- When total plant inflow does not exceed capacity, the CSO rate vanishes. -/
theorem csoRate_of_le {qInTilde qMax : ℝ} (h : qInTilde ≤ qMax) :
    csoRate qInTilde qMax = 0 :=
  csoRate_eq_zero_iff.mpr h

/-- When total plant inflow is at least capacity, the CSO rate equals the excess inflow
`qInTilde - qMax`. -/
theorem csoRate_of_ge {qInTilde qMax : ℝ} (h : qMax ≤ qInTilde) :
    csoRate qInTilde qMax = qInTilde - qMax :=
  max_eq_left (sub_nonneg.mpr h)

/-- Subtracting the CSO rate from total plant inflow saturates plant effluent at
`\min(\tilde{Q}_i^{\mathrm{in}}, Q_i^{\max})`. -/
@[simp, grind =]
theorem sub_csoRate_eq_min (qInTilde qMax : ℝ) :
    qInTilde - csoRate qInTilde qMax = min qInTilde qMax := by
  rcases le_total qInTilde qMax with h | h
  · rw [csoRate_of_le h, sub_zero, min_eq_left h]
  · rw [csoRate_of_ge h, min_eq_right h]
    ring

/-- Treated plant flow remaining after CSO never exceeds plant capacity `qMax`. -/
theorem sub_csoRate_le (qInTilde qMax : ℝ) :
    qInTilde - csoRate qInTilde qMax ≤ qMax := by
  rw [sub_csoRate_eq_min]
  exact min_le_right qInTilde qMax

/-- If plant effluent `qOut` satisfies the exact CSO balance `qInTilde - csoRate qInTilde qMax =
qOut` and inflow is at least `qMin` with `qMin ≤ qMax`, then `qOut` lies in `[qMin, qMax]`. -/
theorem mem_plantFlowBounds_of_cso_eq {qInTilde qMax qMin qOut : ℝ}
    (hEq : qInTilde - csoRate qInTilde qMax = qOut)
    (hMinIn : qMin ≤ qInTilde) (hMinMax : qMin ≤ qMax) :
    qMin ≤ qOut ∧ qOut ≤ qMax := by
  rw [← hEq, sub_csoRate_eq_min]
  exact ⟨le_min hMinIn hMinMax, min_le_right qInTilde qMax⟩

/-- Equivalence between the linear CSO epigraph constraints `0 ≤ qCSO`, `qInTilde - qCSO = qOut`,
`qOut ≤ qMax` and the epigraph inequality `csoRate qInTilde qMax ≤ qCSO` coupled with `qInTilde -
qCSO = qOut`. -/
theorem mem_csoEpigraph_iff {qMax : ℝ} {p : ℝ × ℝ × ℝ} :
    (0 ≤ p.2.2 ∧ p.1 - p.2.2 = p.2.1 ∧ p.2.1 ≤ qMax) ↔
      p.1 - p.2.2 = p.2.1 ∧ csoRate p.1 qMax ≤ p.2.2 := by
  rw [csoRate_def, max_le_iff]
  constructor
  · rintro ⟨h0, hEq, hMax⟩
    refine ⟨hEq, ?_, h0⟩
    linarith
  · rintro ⟨hEq, hSub, h0⟩
    refine ⟨h0, hEq, ?_⟩
    linarith

/-- The exact piecewise-linear CSO equality graph `{(qInTilde, qOut) | qOut = qInTilde -
csoRate qInTilde qMax}` is nonconvex in `ℝ × ℝ` for every capacity `qMax`. -/
theorem not_convex_csoEqualityGraph (qMax : ℝ) :
    ¬ Convex ℝ {p : ℝ × ℝ | p.2 = p.1 - csoRate p.1 qMax} := by
  intro hConv
  let x : ℝ × ℝ := (qMax - 1, qMax - 1)
  let y : ℝ × ℝ := (qMax + 1, qMax)
  have hx : x ∈ {p : ℝ × ℝ | p.2 = p.1 - csoRate p.1 qMax} := by
    simp only [Set.mem_ofPred_eq, sub_csoRate_eq_min, x]
    exact (min_eq_left (by linarith)).symm
  have hy : y ∈ {p : ℝ × ℝ | p.2 = p.1 - csoRate p.1 qMax} := by
    simp only [Set.mem_ofPred_eq, sub_csoRate_eq_min, y]
    exact (min_eq_right (by linarith)).symm
  have hmid := hConv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, sub_csoRate_eq_min, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, x, y] at hmid
  have hfst : (1 / 2 : ℝ) * (qMax - 1) + (1 / 2 : ℝ) * (qMax + 1) = qMax := by ring
  rw [hfst, min_self] at hmid
  linarith

/-- The linear CSO epigraph relaxation
`{(qInTilde, qOut, qCSO) | 0 ≤ qCSO ∧ qInTilde - qCSO = qOut ∧ qOut ≤ qMax}` is a convex
polyhedron in `ℝ × ℝ × ℝ`. -/
theorem isConvexPolyhedron_csoEpigraph (qMax : ℝ) :
    TauCeti.IsConvexPolyhedron
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2 ∧ p.1 - p.2.2 = p.2.1 ∧ p.2.1 ≤ qMax} := by
  let l1 : (ℝ × ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).toContinuousAffineMap
  let l2 : (ℝ × ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).toContinuousAffineMap
  let l3 : (ℝ × ℝ × ℝ) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).toContinuousAffineMap
  let cMax : (ℝ × ℝ × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (ℝ × ℝ × ℝ) qMax
  have hPoly :=
    ((TauCeti.isConvexPolyhedron_setOf_le (-l3)).inter
      ((TauCeti.isConvexPolyhedron_setOf_le (l1 - l3 - l2)).inter
        (TauCeti.isConvexPolyhedron_setOf_le (l2 - (l1 - l3))))).inter
      (TauCeti.isConvexPolyhedron_setOf_le (l2 - cMax))
  convert hPoly using 1
  ext ⟨p1, p2, p3⟩
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ContinuousAffineMap.neg_apply,
    ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousAffineMap.coe_const, Function.const_apply, l1, l2, l3, cMax]
  constructor
  · rintro ⟨h0, hEq, hMax⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h0, h1, h2⟩, hMax⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The linear CSO epigraph relaxation
`{(qInTilde, qOut, qCSO) | 0 ≤ qCSO ∧ qInTilde - qCSO = qOut ∧ qOut ≤ qMax}` is convex in
`ℝ × ℝ × ℝ`. -/
theorem convex_csoEpigraph (qMax : ℝ) :
    Convex ℝ {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2 ∧ p.1 - p.2.2 = p.2.1 ∧ p.2.1 ≤ qMax} :=
  (isConvexPolyhedron_csoEpigraph qMax).convex

end CSODynamics

section PlantCSOBalance

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Exact plant combined-sewer-overflow relation `\tilde{Q}_i^{\mathrm{in}} - Q_i^{\mathrm{CSO}} =
Q_i^{\mathrm{out}}` across all treatment plants `i \in \mathcal{T}`. -/
def HasPlantCSOBalance (net : SewerNetwork S) (qIn qOut : S → ℝ) (qPipe : S × S → ℝ) : Prop :=
  ∀ i ∈ net.plants,
    totalInflow qIn qPipe i - csoRate (totalInflow qIn qPipe i) (net.plantFlowMax i) = qOut i

/-- Unfolding characterization of `HasPlantCSOBalance`. -/
theorem hasPlantCSOBalance_def (net : SewerNetwork S) (qIn qOut : S → ℝ) (qPipe : S × S → ℝ) :
    HasPlantCSOBalance net qIn qOut qPipe ↔
      ∀ i ∈ net.plants,
        totalInflow qIn qPipe i - csoRate (totalInflow qIn qPipe i) (net.plantFlowMax i) = qOut i :=
  Iff.rfl

@[simp, grind =]
theorem hasPlantCSOBalance_iff {net : SewerNetwork S} {qIn qOut : S → ℝ} {qPipe : S × S → ℝ} :
    HasPlantCSOBalance net qIn qOut qPipe ↔
      ∀ i ∈ net.plants,
        totalInflow qIn qPipe i - csoRate (totalInflow qIn qPipe i) (net.plantFlowMax i) = qOut i :=
  Iff.rfl

end PlantCSOBalance

/-! ### Continuous-Time Biochemical Mass Balance -/

section InletConcentration

variable {S : Type*} [Fintype S]

/-- Flow-weighted treatment-plant inlet concentration
`\xi_i^{\mathrm{in}}(c) = (\sum_j Q_{ji} \xi_j(c)) / \tilde{Q}_i^{\mathrm{in}}` of biochemical
species `c` entering tank `i`. -/
noncomputable def plantInletConc {m : ℕ} (qInTilde : ℝ) (qPipe : S × S → ℝ)
    (ξ : S → Fin m → ℝ) (i : S) (c : Fin m) : ℝ :=
  (∑ j, qPipe (j, i) * ξ j c) / qInTilde

/-- Unfolding equation for `plantInletConc`. -/
theorem plantInletConc_def {m : ℕ} (qInTilde : ℝ) (qPipe : S × S → ℝ)
    (ξ : S → Fin m → ℝ) (i : S) (c : Fin m) :
    plantInletConc qInTilde qPipe ξ i c = (∑ j, qPipe (j, i) * ξ j c) / qInTilde :=
  rfl

@[simp, grind =]
theorem plantInletConc_zero_conc {m : ℕ} (qInTilde : ℝ) (qPipe : S × S → ℝ)
    (i : S) (c : Fin m) :
    plantInletConc qInTilde qPipe 0 i c = 0 := by
  simp [plantInletConc]

/-- Multiplying `plantInletConc` by a nonzero total inflow `qInTilde` recovers the total incoming
pipe mass flux `\sum_j Q_{ji} \xi_j(c)`. -/
theorem mul_plantInletConc_eq_sum {m : ℕ} {qInTilde : ℝ} (hq : qInTilde ≠ 0)
    (qPipe : S × S → ℝ) (ξ : S → Fin m → ℝ) (i : S) (c : Fin m) :
    qInTilde * plantInletConc qInTilde qPipe ξ i c = ∑ j, qPipe (j, i) * ξ j c :=
  mul_div_cancel₀ _ hq

/-- Under positive total inflow `0 < qInTilde`, nonnegative incoming pipe flows, and nonnegative
upstream concentrations, the plant inlet concentration is nonnegative. -/
theorem plantInletConc_nonneg {m : ℕ} {qInTilde : ℝ} {qPipe : S × S → ℝ}
    {ξ : S → Fin m → ℝ} {i : S} {c : Fin m}
    (hqIn : 0 < qInTilde) (hqPipe : ∀ j, 0 ≤ qPipe (j, i)) (hξ : ∀ j, 0 ≤ ξ j c) :
    0 ≤ plantInletConc qInTilde qPipe ξ i c := by
  rw [plantInletConc_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hqPipe j) (hξ j)) hqIn.le

/-- When external influent into plant `i` vanishes (`qIn i = 0`), total inflow is strictly
positive, incoming pipe flows are nonnegative, and upstream concentrations of species `c` are
bounded above by `B`, the flow-weighted plant inlet concentration is also bounded above by `B`. -/
theorem plantInletConc_le_bound {m : ℕ} {qIn : S → ℝ} {qPipe : S × S → ℝ}
    {ξ : S → Fin m → ℝ} {i : S} {c : Fin m} {B : ℝ}
    (hqInZero : qIn i = 0) (hPos : 0 < totalInflow qIn qPipe i)
    (hqPipe : ∀ j, 0 ≤ qPipe (j, i)) (hBound : ∀ j, ξ j c ≤ B) :
    plantInletConc (totalInflow qIn qPipe i) qPipe ξ i c ≤ B := by
  rw [plantInletConc_def, div_le_iff₀ hPos]
  calc
    ∑ j, qPipe (j, i) * ξ j c ≤ ∑ j, qPipe (j, i) * B :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBound j) (hqPipe j)
    _ = (∑ j, qPipe (j, i)) * B := (Finset.sum_mul _ _ B).symm
    _ = B * totalInflow qIn qPipe i := by
      rw [totalInflow_def, hqInZero, zero_add, mul_comm]

/-- Product-rule equivalence for a well-mixed storage tank: given volume conservation
`dV_i / dt = \tilde{Q}_i^{\mathrm{in}} - \tilde{Q}_i^{\mathrm{out}}` and differentiability of
species concentration `\xi_i(c)` with derivative `\xi'(c)`, the conservative mass-balance equation
`d(V_i \xi_i(c)) / dt = Q_i^{\mathrm{in}} \xi_i^{\mathrm{in}}(c) -
\tilde{Q}_i^{\mathrm{out}} \xi_i(c) + \sum_j Q_{ji} \xi_j(c)` holds if and only if `\xi'(c)`
satisfies the advective mixing law `V_i \xi'(c) = Q_i^{\mathrm{in}} (\xi_i^{\mathrm{in}}(c) -
\xi_i(c)) + \sum_j Q_{ji} (\xi_j(c) - \xi_i(c))`. -/
theorem hasDerivAt_tankMass_iff_advective {m : ℕ}
    {V : ℝ → S → ℝ} {ξ ξIn : ℝ → S → Fin m → ℝ}
    {qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ}
    {i : S} {c : Fin m} {t : ℝ} {ξ' : Fin m → ℝ}
    (hV : HasDerivAt (fun τ ↦ V τ i)
      (totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) t)
    (hξ : HasDerivAt (fun τ ↦ ξ τ i c) (ξ' c) t) :
    HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
      (qIn t i * ξIn t i c - totalOutflow (qF t) (qOut t) (qPipe t) i * ξ t i c +
        ∑ j, qPipe t (j, i) * ξ t j c) t ↔
      V t i * ξ' c =
        qIn t i * (ξIn t i c - ξ t i c) + ∑ j, qPipe t (j, i) * (ξ t j c - ξ t i c) := by
  have hProd : HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
      ((totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) * ξ t i c +
        V t i * ξ' c) t :=
    hV.fun_mul hξ
  have hAlg :
      ((totalInflow (qIn t) (qPipe t) i - totalOutflow (qF t) (qOut t) (qPipe t) i) * ξ t i c +
          V t i * ξ' c =
        qIn t i * ξIn t i c - totalOutflow (qF t) (qOut t) (qPipe t) i * ξ t i c +
          ∑ j, qPipe t (j, i) * ξ t j c) ↔
        V t i * ξ' c =
          qIn t i * (ξIn t i c - ξ t i c) + ∑ j, qPipe t (j, i) * (ξ t j c - ξ t i c) := by
    have hSumDiff :
        ∑ j, qPipe t (j, i) * (ξ t j c - ξ t i c) =
          (∑ j, qPipe t (j, i) * ξ t j c) - (∑ j, qPipe t (j, i)) * ξ t i c := by
      rw [Finset.sum_mul]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [totalInflow_def, hSumDiff]
    constructor <;> intro h <;> linarith
  constructor
  · intro hMass
    exact hAlg.mp (hProd.unique hMass)
  · intro hAdv
    exact hAlg.mpr hAdv ▸ hProd

end InletConcentration

section NetworkMassDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time biochemical mass-balance differential equations
`d(V_i \xi_i(c)) / dt = Q_i^{\mathrm{in}} \xi_i^{\mathrm{in}}(c) -
\tilde{Q}_i^{\mathrm{out}} \xi_i(c) + \sum_j Q_{ji} \xi_j(c)` on a time domain `s` for all dynamic
non-plant storage tanks `i \notin \mathcal{T}` and biochemical species `c`. -/
def HasNonPlantMassDynamicsOn {m : ℕ} (net : SewerNetwork S)
    (V : ℝ → S → ℝ) (ξ ξIn : ℝ → S → Fin m → ℝ)
    (qIn qF qOut : ℝ → S → ℝ) (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) : Prop :=
  ∀ i ∉ net.plants, ∀ c : Fin m, ∀ t ∈ s,
    HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
      (qIn t i * ξIn t i c - totalOutflow (qF t) (qOut t) (qPipe t) i * ξ t i c +
        ∑ j, qPipe t (j, i) * ξ t j c) t

/-- Unfolding characterization of `HasNonPlantMassDynamicsOn`. -/
theorem hasNonPlantMassDynamicsOn_def {m : ℕ} (net : SewerNetwork S)
    (V : ℝ → S → ℝ) (ξ ξIn : ℝ → S → Fin m → ℝ)
    (qIn qF qOut : ℝ → S → ℝ) (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) :
    HasNonPlantMassDynamicsOn net V ξ ξIn qIn qF qOut qPipe s ↔
      ∀ i ∉ net.plants, ∀ c : Fin m, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
          (qIn t i * ξIn t i c - totalOutflow (qF t) (qOut t) (qPipe t) i * ξ t i c +
            ∑ j, qPipe t (j, i) * ξ t j c) t :=
  Iff.rfl

@[simp, grind =]
theorem hasNonPlantMassDynamicsOn_iff {m : ℕ} {net : SewerNetwork S}
    {V : ℝ → S → ℝ} {ξ ξIn : ℝ → S → Fin m → ℝ}
    {qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ} :
    HasNonPlantMassDynamicsOn net V ξ ξIn qIn qF qOut qPipe s ↔
      ∀ i ∉ net.plants, ∀ c : Fin m, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
          (qIn t i * ξIn t i c - totalOutflow (qF t) (qOut t) (qPipe t) i * ξ t i c +
            ∑ j, qPipe t (j, i) * ξ t j c) t :=
  Iff.rfl

/-- Continuous-time biochemical reaction-advection concentration dynamics
`d\xi_i / dt = \kappa_i \phi_i(\xi_i) + (Q_i^{\mathrm{out}} / \bar{V}_i)
(\xi_i^{\mathrm{in}} - \xi_i)` on a time domain `s` for all constant-volume treatment plants
`i \in \mathcal{T}`. -/
def HasPlantConcDynamicsOn {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    (net : SewerNetwork S) (ξ : ℝ → S → Fin m → ℝ)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℝ → S → ℝ) (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) : Prop :=
  ∀ i ∈ net.plants, ∀ c : Fin m, ∀ t ∈ s,
    HasDerivAt (fun τ ↦ ξ τ i c)
      ((κ i *ᵥ φ i (ξ t i)) c +
        (qOut t i / net.plantVol i) *
          (plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c -
            ξ t i c)) t

/-- Unfolding characterization of `HasPlantConcDynamicsOn`. -/
theorem hasPlantConcDynamicsOn_def {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    (net : SewerNetwork S) (ξ : ℝ → S → Fin m → ℝ)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℝ → S → ℝ) (qPipe : ℝ → S × S → ℝ) (s : Set ℝ) :
    HasPlantConcDynamicsOn net ξ κ φ qIn qOut qPipe s ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ ξ τ i c)
          ((κ i *ᵥ φ i (ξ t i)) c +
            (qOut t i / net.plantVol i) *
              (plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c -
                ξ t i c)) t :=
  Iff.rfl

@[simp, grind =]
theorem hasPlantConcDynamicsOn_iff {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    {net : SewerNetwork S} {ξ : ℝ → S → Fin m → ℝ}
    {κ : (i : S) → Matrix (Fin m) (R i) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → R i → ℝ}
    {qIn qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ} :
    HasPlantConcDynamicsOn net ξ κ φ qIn qOut qPipe s ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ t ∈ s,
        HasDerivAt (fun τ ↦ ξ τ i c)
          ((κ i *ᵥ φ i (ξ t i)) c +
            (qOut t i / net.plantVol i) *
              (plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c -
                ξ t i c)) t :=
  Iff.rfl

/-- When CSO vanishes (`csoRate = 0`) at a treatment plant `i \in \mathcal{T}` with zero direct
external influent (`qIn t i = 0`) and nonnegative incoming pipe flows, scaling the plant
concentration ODE by the constant operating volume `\bar{V}_i` yields the conservative plant mass
rate `\bar{V}_i (\kappa_i \phi_i(\xi_i))(c) + \sum_j Q_{ji} \xi_j(c) - Q_i^{\mathrm{out}}
\xi_i(c)`. -/
theorem hasDerivAt_plantMass_of_cso_zero {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    {net : SewerNetwork S} {ξ : ℝ → S → Fin m → ℝ}
    {κ : (i : S) → Matrix (Fin m) (R i) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → R i → ℝ}
    {qIn qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ}
    {i : S} {t : ℝ} (c : Fin m)
    (hDyn : HasPlantConcDynamicsOn net ξ κ φ qIn qOut qPipe s)
    (hi : i ∈ net.plants) (ht : t ∈ s)
    (hqIn : qIn t i = 0) (hqPipe : ∀ j, 0 ≤ qPipe t (j, i))
    (hCSOEq :
      totalInflow (qIn t) (qPipe t) i -
        csoRate (totalInflow (qIn t) (qPipe t) i) (net.plantFlowMax i) = qOut t i)
    (hCSOZero : csoRate (totalInflow (qIn t) (qPipe t) i) (net.plantFlowMax i) = 0) :
    HasDerivAt (fun τ ↦ net.plantVol i * ξ τ i c)
      (net.plantVol i * (κ i *ᵥ φ i (ξ t i)) c +
        (∑ j, qPipe t (j, i) * ξ t j c) - qOut t i * ξ t i c) t := by
  have hConc := (hDyn i hi c t ht).const_mul (net.plantVol i)
  have hVne : net.plantVol i ≠ 0 := net.plantVol_ne_zero hi
  have hqOutEq : qOut t i = totalInflow (qIn t) (qPipe t) i := by linarith
  have hInletMass :
      qOut t i * plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c =
        ∑ j, qPipe t (j, i) * ξ t j c := by
    by_cases hTot : totalInflow (qIn t) (qPipe t) i = 0
    · have hSumZero : ∑ j, qPipe t (j, i) = 0 := by
        simpa [totalInflow, hqIn] using hTot
      have hPipeZero : ∀ j, qPipe t (j, i) = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hqPipe k).mp hSumZero j (Finset.mem_univ j)
      simp [hqOutEq, hTot, hPipeZero]
    · rw [hqOutEq, mul_plantInletConc_eq_sum hTot]
  convert hConc using 1
  calc
    net.plantVol i * (κ i *ᵥ φ i (ξ t i)) c +
        (∑ j, qPipe t (j, i) * ξ t j c) - qOut t i * ξ t i c
        = net.plantVol i * (κ i *ᵥ φ i (ξ t i)) c +
            qOut t i *
              (plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c -
                ξ t i c) := by
          rw [← hInletMass]
          ring
    _ = net.plantVol i * ((κ i *ᵥ φ i (ξ t i)) c +
          (qOut t i / net.plantVol i) *
            (plantInletConc (totalInflow (qIn t) (qPipe t) i) (qPipe t) (ξ t) i c -
              ξ t i c)) := by
          field_simp [hVne]

/-- Global conservative mass balance: in a closed (`qIn t = 0`, `qOut t = 0`, `qF t = 0`),
non-reacting (`κ = 0`) sewer network with zero CSO (`csoRate = 0`) and nonnegative pipe flows, the
total network mass `\sum_{i \notin \mathcal{T}} V_i \xi_i(c) + \sum_{i \in \mathcal{T}} \bar{V}_i
\xi_i(c)` of every biochemical species `c` has time derivative `0`. -/
theorem hasDerivAt_total_network_mass_eq_zero_of_closed {m : ℕ}
    {R : S → Type*} [∀ i, Fintype (R i)]
    {net : SewerNetwork S} {V : ℝ → S → ℝ} {ξ ξIn : ℝ → S → Fin m → ℝ}
    {κ : (i : S) → Matrix (Fin m) (R i) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → R i → ℝ}
    {qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ} {t : ℝ}
    (c : Fin m)
    (hNonPlant : HasNonPlantMassDynamicsOn net V ξ ξIn qIn qF qOut qPipe s)
    (hPlant : HasPlantConcDynamicsOn net ξ κ φ qIn qOut qPipe s)
    (hAdm : IsPlantFlowAdmissible net (qIn t) (qF t) (qPipe t))
    (hCSOBal : HasPlantCSOBalance net (qIn t) (qOut t) (qPipe t))
    (hCSOZero : ∀ i ∈ net.plants,
      csoRate (totalInflow (qIn t) (qPipe t) i) (net.plantFlowMax i) = 0)
    (hqPipe : ∀ e, 0 ≤ qPipe t e)
    (hqIn : qIn t = 0) (hqOut : qOut t = 0) (hqF : qF t = 0) (hκ : κ = 0)
    (ht : t ∈ s) :
    HasDerivAt
      (fun τ ↦ (∑ i ∈ net.nonPlantTanks, V τ i * ξ τ i c) +
        ∑ i ∈ net.plants, net.plantVol i * ξ τ i c) 0 t := by
  have hNP : ∀ i ∈ net.nonPlantTanks,
      HasDerivAt (fun τ ↦ V τ i * ξ τ i c)
        ((∑ j, qPipe t (j, i) * ξ t j c) - ∑ k, qPipe t (i, k) * ξ t i c) t := by
    intro i hi
    have hi' : i ∉ net.plants := mem_nonPlantTanks.mp hi
    convert hNonPlant i hi' c t ht using 1
    simp only [hqIn, hqOut, hqF, Pi.zero_apply, zero_mul, totalOutflow_def, zero_add,
      Finset.sum_mul]
    ring
  have hP : ∀ i ∈ net.plants,
      HasDerivAt (fun τ ↦ net.plantVol i * ξ τ i c)
        ((∑ j, qPipe t (j, i) * ξ t j c) - ∑ k, qPipe t (i, k) * ξ t i c) t := by
    intro i hi
    have hqIn_i : qIn t i = 0 := by simp [hqIn]
    have hMass := hasDerivAt_plantMass_of_cso_zero c hPlant hi ht hqIn_i
      (fun j ↦ hqPipe (j, i)) (hCSOBal i hi) (hCSOZero i hi)
    have hOutPipes : ∀ k, qPipe t (i, k) = 0 := (hAdm i hi).2.2
    convert hMass using 1
    simp [hκ, hqOut, hOutPipes]
  have hSum := (HasDerivAt.fun_sum hNP).fun_add (HasDerivAt.fun_sum hP)
  convert hSum using 1
  have hAll :
      (∑ i ∈ net.nonPlantTanks,
          ((∑ j, qPipe t (j, i) * ξ t j c) - ∑ k, qPipe t (i, k) * ξ t i c)) +
        (∑ i ∈ net.plants,
          ((∑ j, qPipe t (j, i) * ξ t j c) - ∑ k, qPipe t (i, k) * ξ t i c)) =
        ∑ i, ((∑ j, qPipe t (j, i) * ξ t j c) - ∑ k, qPipe t (i, k) * ξ t i c) :=
    (net.sum_univ_eq_sum_nonPlantTanks_add_sum_plants _).symm
  rw [hAll, Finset.sum_sub_distrib]
  have hComm :
      (∑ i, ∑ j, qPipe t (j, i) * ξ t j c) = ∑ i, ∑ k, qPipe t (i, k) * ξ t i c :=
    Finset.sum_comm
  linarith

end NetworkMassDynamics

/-! ### Non-Vacuity Witness for Closed-Network Mass Conservation -/

/-- `sampleThreeTankNetwork` admits a smooth closed-network trajectory with strictly positive
internal pipe flow `qPipe 0 (0, 1) = 1` from virtual tank `0` into real tank `1`, distinct tank
concentrations, and time-varying storage volumes satisfying all hypotheses of
`hasDerivAt_total_network_mass_eq_zero_of_closed`. -/
theorem exists_nontrivial_closed_trajectory_sampleThreeTankNetwork :
    ∃ (V : ℝ → Fin 3 → ℝ) (ξ : ℝ → Fin 3 → Fin 1 → ℝ) (qPipe : ℝ → Fin 3 × Fin 3 → ℝ),
      0 < qPipe 0 (0, 1) ∧
      IsPipeSupported sampleThreeTankNetwork (qPipe 0) ∧
      HasVolumeDynamicsOn sampleThreeTankNetwork V 0 0 0 qPipe (Set.Ioo (-10) 10) ∧
      HasNonPlantMassDynamicsOn sampleThreeTankNetwork V ξ 0 0 0 0 qPipe (Set.Ioo (-10) 10) ∧
      HasPlantConcDynamicsOn sampleThreeTankNetwork ξ
        (0 : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ _ ↦ 0) 0 0 qPipe (Set.Ioo (-10) 10) ∧
      HasDerivAt
        (fun τ ↦ (∑ i ∈ sampleThreeTankNetwork.nonPlantTanks, V τ i * ξ τ i 0) +
          ∑ i ∈ sampleThreeTankNetwork.plants, sampleThreeTankNetwork.plantVol i * ξ τ i 0)
        0 0 := by
  let V : ℝ → Fin 3 → ℝ := fun τ i ↦
    if i = 0 then 10 - τ else if i = 1 then 20 + τ else 500
  let ξ : ℝ → Fin 3 → Fin 1 → ℝ := fun τ i _ ↦
    if i = 0 then 2 else if i = 1 then (20 + 2 * τ) / (20 + τ) else 3
  let qPipe : ℝ → Fin 3 × Fin 3 → ℝ := fun _ e ↦ if e = (0, 1) then 1 else 0
  have h0in : (0 : ℝ) ∈ Set.Ioo (-10 : ℝ) 10 := by norm_num
  have hSupp : IsPipeSupported sampleThreeTankNetwork (qPipe 0) := by
    intro e he
    have hne : e ≠ (0, 1) := fun h ↦ he (by rw [h]; decide)
    simp [qPipe, hne]
  have hVol : HasVolumeDynamicsOn sampleThreeTankNetwork V 0 0 0 qPipe (Set.Ioo (-10) 10) := by
    intro i hi t _
    have hi01 : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hi (by decide))
    rcases hi01 with rfl | rfl
    · convert (hasDerivAt_const t (10 : ℝ)).fun_sub (hasDerivAt_id' t) using 1
      · ext τ
        simp [V]
      · simp [totalInflow, totalOutflow, qPipe]
    · convert (hasDerivAt_const t (20 : ℝ)).fun_add (hasDerivAt_id' t) using 1
      · ext τ
        have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
        simp [V, h1ne0]
      · simp [totalInflow, totalOutflow, qPipe]
  have hNP : HasNonPlantMassDynamicsOn sampleThreeTankNetwork V ξ 0 0 0 0 qPipe
      (Set.Ioo (-10) 10) := by
    intro i hi c t ht
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    have hi01 : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hi (by decide))
    rcases hi01 with rfl | rfl
    · convert ((hasDerivAt_const t (10 : ℝ)).fun_sub (hasDerivAt_id' t)).mul_const (2 : ℝ)
        using 1
      · ext τ
        simp [V, ξ]
      · simp [totalOutflow, qPipe, ξ]
    · have hLin : HasDerivAt (fun τ ↦ 20 + 2 * τ) (0 + 2 * 1) t :=
        (hasDerivAt_const t (20 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (2 : ℝ))
      have hEv : (fun τ ↦ V τ 1 * ξ τ 1 0) =ᶠ[nhds t] (fun τ ↦ 20 + 2 * τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        have hpos : (20 : ℝ) + τ ≠ 0 := by linarith [hτ.1]
        have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
        simp only [V, ξ, h1ne0, ↓reduceIte]
        exact mul_div_cancel₀ (20 + 2 * τ) hpos
      convert hLin.congr_of_eventuallyEq hEv using 1
      simp [totalOutflow, qPipe, ξ, Fin.sum_univ_three]
  have hP : HasPlantConcDynamicsOn sampleThreeTankNetwork ξ
      (0 : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ _ ↦ 0) 0 0 qPipe (Set.Ioo (-10) 10) := by
    intro i hi c t _
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    convert hasDerivAt_const t (3 : ℝ) using 1
    · ext τ
      have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
      have h2ne1 : (2 : Fin 3) ≠ 1 := by decide
      simp [ξ, h2ne0, h2ne1]
    · simp
  have hAdm : IsPlantFlowAdmissible sampleThreeTankNetwork 0 0 (qPipe 0) := by
    intro i hi
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    simp [qPipe]
  have hCSOBal : HasPlantCSOBalance sampleThreeTankNetwork 0 0 (qPipe 0) := by
    intro i hi
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    have hIn0 : totalInflow 0 (qPipe 0) 2 = 0 := by
      simp [totalInflow, qPipe]
    rw [hIn0, csoRate_of_le (by norm_num [sampleThreeTankNetwork])]
    norm_num
  have hCSOZero : ∀ i ∈ sampleThreeTankNetwork.plants,
      csoRate (totalInflow 0 (qPipe 0) i) (sampleThreeTankNetwork.plantFlowMax i) = 0 := by
    intro i hi
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    have hIn0 : totalInflow 0 (qPipe 0) 2 = 0 := by
      simp [totalInflow, qPipe]
    rw [hIn0]
    exact csoRate_of_le (by norm_num [sampleThreeTankNetwork])
  have hPipeNonneg : ∀ e, 0 ≤ qPipe 0 e := by
    intro e
    by_cases he : e = (0, 1) <;> simp [qPipe, he]
  refine ⟨V, ξ, qPipe, by simp [qPipe], hSupp, hVol, hNP, hP, ?_⟩
  exact hasDerivAt_total_network_mass_eq_zero_of_closed 0 hNP hP hAdm hCSOBal hCSOZero
    hPipeNonneg rfl rfl rfl rfl h0in

end Papers.arxiv_2510_03918

end
