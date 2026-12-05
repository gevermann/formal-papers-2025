module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
"Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses", arXiv:2504.06078 (v1,
submitted 2025-04-08), https://arxiv.org/abs/2504.06078. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical models, equivalences, and properties translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sum
public import TauCeti.Combinatorics.Network.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective Electric Bus Charging: Core Models, Objectives, and Network Carriers

Foundational definitions and API lemmas for the deterministic day-ahead electric bus charging
problem of Winschermann, van der Bijl, Gerards, and Hurink (`arXiv:2504.06078v1`).

## Main declarations

- **Jobs, intervals, and instances**: `ChargingJob`, `IntervalWindow`, `IntervalWindow.length`,
  `IntervalWindow.containsJobWindow`, `unitWindow`, `unitWindow_length`, `ChargingInstance`,
  `ChargingInstance.ofWindows`, `ChargingInstance.availableJobs`,
  `ChargingInstance.availableIntervals`, `ChargingInstance.aggLoad`,
  `ChargingInstance.sum_aggLoad_eq_sum_availableIntervals`, `ChargingInstance.restrictSchedule`,
  `ChargingInstance.supportedScheduleEquivSubtype` (in namespace `Papers.arxiv_2504_06078`).
- **Feasibility predicates and sets**: `ChargingInstance.IsFeasible`,
  `ChargingInstance.IsTightSchedule`, `ChargingInstance.IsCapFeasible`,
  `ChargingInstance.feasibleSet`, `ChargingInstance.tightSet`, `ChargingInstance.capFeasibleSet`,
  and field/bound projections (`zero_of_not_avail`, `energyReq_le_sum`, `nonneg_of_avail`,
  `nonneg`, `le_maxRate_of_avail`, `aggLoad_nonneg`).
- **Objectives and evaluation metrics**: `co2Cost`, `flatnessObj`, `weightedObj`,
  `shiftedFlatnessObj`, `peakPower`, `unitPeakPower`, `unitPeakPower_eq_peakPower_one`.
- **Minimum-cost flow network carrier**: `FlowVertex`, `FlowVertex.equivSum`, `FlowHom`,
  `flowCap`, `uncapSinkBound`, `flowCost`.
- **Bipartite bus-to-line matching carrier**: `BusArrival`, `BusLine`, `depotCompatGraph`,
  `depotCompatGraph_adj`, `depotCompatGraph_adj_inl_inr`, `depotCompatGraph_adj_inl_inl`,
  `depotCompatGraph_adj_inr_inr`.

## Source correspondence

Corresponds to `main.tex` (Section 2):
- `\label{sec:busproblemDescr}`, `\label{eq:busMIP}`–`\label{eq:busMIPspeedlimit}`: `ChargingJob`,
  `IntervalWindow`, `unitWindow`, `ChargingInstance`, `ofWindows`, `availableJobs`,
  `availableIntervals`, `aggLoad`, `IsFeasible`, `IsTightSchedule`, `IsCapFeasible`.
- `\label{sec:method:obj:cotwo}`, `\label{eq:costobjectiveDiscretized}`,
  `\label{fig:mincostflowNetwork}`: `co2Cost`, `FlowVertex`, `FlowHom`, `flowCap`,
  `uncapSinkBound`, `flowCost`.
- `\label{sec:method:obj:flat}`, `\label{eq:flatobjectiveDiscretized}`: `flatnessObj`.
- `\label{sec:method:obj:weighted}`, `\label{eq:weightedobjectiveDiscretized}`,
  `\label{eq:objectiveMinCostTransformed}`: `weightedObj`, `shiftedFlatnessObj`.
- `\label{sec:busData}`: `BusArrival`, `BusLine`, `depotCompatGraph`.
- `\label{bus:sec:evalmetrics}`: `peakPower`, `unitPeakPower`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06078

/-! ### Jobs, time intervals, and charging instances -/

/-- A bus charging job with arrival time, departure time, energy requirement,
and maximum charging rate per unit interval. -/
@[ext]
structure ChargingJob where
  /-- Arrival time $a_j$. -/
  arrival : ℝ
  /-- Departure time $d_j$. -/
  departure : ℝ
  /-- Required charging energy $e_j$. -/
  energyReq : ℝ
  /-- Maximum energy $\ell_j$ chargeable to the job in a unit-sized interval. -/
  maxRate : ℝ

/-- A closed planning time interval $[s, t]$ with start time `startTime` and end time `endTime`. -/
@[ext]
structure IntervalWindow where
  /-- Start time of the interval. -/
  startTime : ℝ
  /-- End time of the interval. -/
  endTime : ℝ

namespace IntervalWindow

/-- The length `w.endTime - w.startTime` of an interval window `w`. -/
def length (w : IntervalWindow) : ℝ := w.endTime - w.startTime
theorem length_def (w : IntervalWindow) : w.length = w.endTime - w.startTime := rfl
@[simp, grind =] theorem length_mk (s t : ℝ) : (⟨s, t⟩ : IntervalWindow).length = t - s := rfl

/-- Job `job` is available throughout interval window `w` when `job.arrival ≤ w.startTime` and
`w.endTime ≤ job.departure`. -/
def containsJobWindow (w : IntervalWindow) (job : ChargingJob) : Prop :=
  job.arrival ≤ w.startTime ∧ w.endTime ≤ job.departure
theorem containsJobWindow_def (w : IntervalWindow) (job : ChargingJob) :
    w.containsJobWindow job = (job.arrival ≤ w.startTime ∧ w.endTime ≤ job.departure) := rfl
@[simp, grind =] theorem containsJobWindow_iff (w : IntervalWindow) (job : ChargingJob) :
    w.containsJobWindow job ↔ job.arrival ≤ w.startTime ∧ w.endTime ≤ job.departure := Iff.rfl

end IntervalWindow

/-- The unit-length time interval $[i, i + 1]$ indexed by `i : ℕ`. -/
def unitWindow (i : ℕ) : IntervalWindow := ⟨i, i + 1⟩
theorem unitWindow_def (i : ℕ) : unitWindow i = ⟨i, i + 1⟩ := rfl
@[simp, grind =] theorem unitWindow_startTime (i : ℕ) : (unitWindow i).startTime = i := rfl
@[simp, grind =] theorem unitWindow_endTime (i : ℕ) : (unitWindow i).endTime = i + 1 := rfl
/-- Every unit window `unitWindow i` has length `1`. -/
@[simp, grind =] theorem unitWindow_length (i : ℕ) : (unitWindow i).length = 1 := by
  simp [IntervalWindow.length_def]

/-- A deterministic electric bus charging instance over interval index type `M` and job index
type `J`, recording job availability `avail i j`, energy requirements `energyReq j`, and
per-interval charging rate bounds `maxRate j`. -/
@[ext]
structure ChargingInstance (M J : Type*) where
  /-- Availability incidence: `avail i j` holds when job `j` is available in interval `i`. -/
  avail : M → J → Prop
  /-- Energy requirement $e_j$ for each job `j`. -/
  energyReq : J → ℝ
  /-- Maximum charging rate $\ell_j$ per unit interval for each job `j`. -/
  maxRate : J → ℝ

namespace ChargingInstance

section Core

variable {M J : Type*}

section

variable (horizon : M → IntervalWindow) (jobs : J → ChargingJob)

/-- Construct a `ChargingInstance` from interval windows `horizon` and charging jobs `jobs`,
taking `avail i j` to hold when `(horizon i).containsJobWindow (jobs j)`. -/
def ofWindows : ChargingInstance M J where
  avail i j := (horizon i).containsJobWindow (jobs j)
  energyReq j := (jobs j).energyReq
  maxRate j := (jobs j).maxRate

theorem ofWindows_def :
    ofWindows horizon jobs =
      { avail := fun i j ↦ (horizon i).containsJobWindow (jobs j)
        energyReq := fun j ↦ (jobs j).energyReq
        maxRate := fun j ↦ (jobs j).maxRate } := rfl
@[simp, grind =] theorem ofWindows_avail (i : M) (j : J) :
    (ofWindows horizon jobs).avail i j ↔ (horizon i).containsJobWindow (jobs j) := Iff.rfl
@[simp, grind =] theorem ofWindows_energyReq (j : J) :
    (ofWindows horizon jobs).energyReq j = (jobs j).energyReq := rfl
@[simp, grind =] theorem ofWindows_maxRate (j : J) :
    (ofWindows horizon jobs).maxRate j = (jobs j).maxRate := rfl

end

/-- The finset $J(i)$ of jobs available during interval `i`. -/
noncomputable def availableJobs [Fintype J] (inst : ChargingInstance M J) (i : M) : Finset J := by
  classical exact Finset.univ.filter fun j ↦ inst.avail i j

/-- The finset $J^{-1}(j)$ of intervals during which job `j` is available. -/
noncomputable def availableIntervals [Fintype M] (inst : ChargingInstance M J) (j : J) :
    Finset M := by
  classical exact Finset.univ.filter fun i ↦ inst.avail i j

theorem availableJobs_def [Fintype J] (inst : ChargingInstance M J) (i : M) :
    inst.availableJobs i = by classical exact Finset.univ.filter fun j ↦ inst.avail i j := rfl
theorem availableIntervals_def [Fintype M] (inst : ChargingInstance M J) (j : J) :
    inst.availableIntervals j =
      by classical exact Finset.univ.filter fun i ↦ inst.avail i j := rfl
@[simp, grind =] theorem mem_availableJobs_iff [Fintype J] (inst : ChargingInstance M J)
    {i : M} {j : J} : j ∈ inst.availableJobs i ↔ inst.avail i j := by
  classical simp [availableJobs]
@[simp, grind =] theorem mem_availableIntervals_iff [Fintype M] (inst : ChargingInstance M J)
    {j : J} {i : M} : i ∈ inst.availableIntervals j ↔ inst.avail i j := by
  classical simp [availableIntervals]

/-- Equivalence between `j ∈ inst.availableJobs i` and `i ∈ inst.availableIntervals j`. -/
theorem mem_availableJobs_iff_mem_availableIntervals [Fintype M] [Fintype J]
    (inst : ChargingInstance M J) {i : M} {j : J} :
    j ∈ inst.availableJobs i ↔ i ∈ inst.availableIntervals j := by simp

/-- Membership in `(ofWindows horizon jobs).availableJobs i` via `containsJobWindow`. -/
theorem ofWindows_availableJobs [Fintype J] (horizon : M → IntervalWindow)
    (jobs : J → ChargingJob) {i : M} {j : J} :
    j ∈ (ofWindows horizon jobs).availableJobs i ↔ (horizon i).containsJobWindow (jobs j) := by
  simp

/-- Membership in `(ofWindows horizon jobs).availableIntervals j` via `containsJobWindow`. -/
theorem ofWindows_availableIntervals [Fintype M] (horizon : M → IntervalWindow)
    (jobs : J → ChargingJob) {j : J} {i : M} :
    i ∈ (ofWindows horizon jobs).availableIntervals j ↔
      (horizon i).containsJobWindow (jobs j) := by simp

end Core

/-! ### Aggregated load, schedule restriction, and feasibility -/

section Schedule

variable {M J : Type*}

section AggLoad

variable [Fintype J] (inst : ChargingInstance M J)

/-- The aggregated load $s(i) = \sum_{j \in J(i)} e_{i,j}$ scheduled during interval `i`. -/
noncomputable def aggLoad (e : M → J → ℝ) (i : M) : ℝ := ∑ j ∈ inst.availableJobs i, e i j

theorem aggLoad_def (e : M → J → ℝ) :
    inst.aggLoad e = fun i ↦ ∑ j ∈ inst.availableJobs i, e i j := rfl
theorem aggLoad_apply (e : M → J → ℝ) (i : M) :
    inst.aggLoad e i = ∑ j ∈ inst.availableJobs i, e i j := rfl
@[simp, grind =] theorem aggLoad_zero (i : M) : inst.aggLoad 0 i = 0 := by simp [aggLoad_apply]
@[simp, grind =] theorem aggLoad_add (e₁ e₂ : M → J → ℝ) (i : M) :
    inst.aggLoad (e₁ + e₂) i = inst.aggLoad e₁ i + inst.aggLoad e₂ i := by
  simp [aggLoad_apply, Finset.sum_add_distrib]
@[simp, grind =] theorem aggLoad_sub (e₁ e₂ : M → J → ℝ) (i : M) :
    inst.aggLoad (e₁ - e₂) i = inst.aggLoad e₁ i - inst.aggLoad e₂ i := by
  simp [aggLoad_apply, Finset.sum_sub_distrib]
@[simp, grind =] theorem aggLoad_smul (c : ℝ) (e : M → J → ℝ) (i : M) :
    inst.aggLoad (c • e) i = c * inst.aggLoad e i := by simp [aggLoad_apply, Finset.mul_sum]

/-- Pointwise monotonicity of aggregated load on available jobs in interval `i`. -/
theorem aggLoad_mono {e₁ e₂ : M → J → ℝ} {i : M}
    (h : ∀ j ∈ inst.availableJobs i, e₁ i j ≤ e₂ i j) :
    inst.aggLoad e₁ i ≤ inst.aggLoad e₂ i := by
  simpa only [aggLoad_apply] using Finset.sum_le_sum h

/-- When `e i j` vanishes off available jobs in interval `i`, `inst.aggLoad e i` equals the full
sum over `J`. -/
theorem aggLoad_eq_sum_univ_of_support {e : M → J → ℝ} {i : M}
    (hsupp : ∀ j, ¬ inst.avail i j → e i j = 0) : inst.aggLoad e i = ∑ j : J, e i j := by
  rw [aggLoad_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hsupp j (by simpa using hj)

/-- Total aggregated energy across all intervals equals total energy charged across all jobs. -/
theorem sum_aggLoad_eq_sum_availableIntervals [Fintype M] (e : M → J → ℝ) :
    ∑ i : M, inst.aggLoad e i = ∑ j : J, ∑ i ∈ inst.availableIntervals j, e i j := by
  classical
  simp_rw [aggLoad_apply, availableJobs_def, availableIntervals_def, Finset.sum_filter]
  exact Finset.sum_comm

end AggLoad

section Support

variable (inst : ChargingInstance M J)

/-- Zero out a schedule `e` on pairs `(i, j)` where job `j` is unavailable in interval `i`. -/
noncomputable def restrictSchedule (e : M → J → ℝ) : M → J → ℝ := by
  classical exact fun i j ↦ if inst.avail i j then e i j else 0

theorem restrictSchedule_def (e : M → J → ℝ) :
    inst.restrictSchedule e =
      by classical exact fun i j ↦ if inst.avail i j then e i j else 0 := rfl
@[simp, grind =] theorem restrictSchedule_of_avail (e : M → J → ℝ) {i : M} {j : J}
    (h : inst.avail i j) : inst.restrictSchedule e i j = e i j := by
  classical simp [restrictSchedule, h]
@[simp, grind =] theorem restrictSchedule_of_not_avail (e : M → J → ℝ) {i : M} {j : J}
    (h : ¬ inst.avail i j) : inst.restrictSchedule e i j = 0 := by
  classical simp [restrictSchedule, h]

/-- Restricting a schedule already supported on available pairs leaves it unchanged. -/
theorem restrictSchedule_eq_self {e : M → J → ℝ} (hsupp : ∀ i j, ¬ inst.avail i j → e i j = 0) :
    inst.restrictSchedule e = e := by
  ext i j; classical by_cases h : inst.avail i j <;> simp [h, hsupp]

@[simp, grind =] theorem aggLoad_restrictSchedule [Fintype J] (e : M → J → ℝ) (i : M) :
    inst.aggLoad (inst.restrictSchedule e) i = inst.aggLoad e i := by
  rw [aggLoad_apply, aggLoad_apply]
  exact Finset.sum_congr rfl fun j hj ↦
    inst.restrictSchedule_of_avail e (inst.mem_availableJobs_iff.1 hj)

/-- Equivalence between schedules supported on available pairs and functions on the subtype
`{p : M × J // inst.avail p.1 p.2}` of decision variables $e_{i,j}$ ($j \in J(i)$). -/
noncomputable def supportedScheduleEquivSubtype :
    {e : M → J → ℝ // ∀ i j, ¬ inst.avail i j → e i j = 0} ≃
      ({p : M × J // inst.avail p.1 p.2} → ℝ) where
  toFun e p := e.1 p.1.1 p.1.2
  invFun f :=
    ⟨by classical exact fun i j ↦ if h : inst.avail i j then f ⟨(i, j), h⟩ else 0,
      fun i j h ↦ by classical simp [h]⟩
  left_inv e := by
    ext i j; classical by_cases h : inst.avail i j <;> simp [h, e.2]
  right_inv f := by ext p; classical simp [p.2]

@[simp, grind =] theorem supportedScheduleEquivSubtype_apply
    (e : {e : M → J → ℝ // ∀ i j, ¬ inst.avail i j → e i j = 0})
    (p : {p : M × J // inst.avail p.1 p.2}) :
    inst.supportedScheduleEquivSubtype e p = e.1 p.1.1 p.1.2 := rfl
@[simp, grind =] theorem supportedScheduleEquivSubtype_symm_apply_of_avail
    (f : {p : M × J // inst.avail p.1 p.2} → ℝ) {i : M} {j : J} (h : inst.avail i j) :
    (inst.supportedScheduleEquivSubtype.symm f).1 i j = f ⟨(i, j), h⟩ := by
  classical simp [supportedScheduleEquivSubtype, h]
@[simp, grind =] theorem supportedScheduleEquivSubtype_symm_apply_of_not_avail
    (f : {p : M × J // inst.avail p.1 p.2} → ℝ) {i : M} {j : J} (h : ¬ inst.avail i j) :
    (inst.supportedScheduleEquivSubtype.symm f).1 i j = 0 :=
  (inst.supportedScheduleEquivSubtype.symm f).2 i j h

end Support

section Feasibility

variable [Fintype M]

section Predicates

variable (inst : ChargingInstance M J)

/-- Feasibility of a charging schedule `e` for `inst`: `e` vanishes off available pairs and
satisfies energy-demand coverage, nonnegativity, and per-interval rate bounds. -/
def IsFeasible (e : M → J → ℝ) : Prop :=
  (∀ i j, ¬ inst.avail i j → e i j = 0) ∧
    (∀ j, inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j) ∧
    (∀ j, ∀ i ∈ inst.availableIntervals j, 0 ≤ e i j) ∧
    (∀ j, ∀ i ∈ inst.availableIntervals j, e i j ≤ inst.maxRate j)

theorem isFeasible_def (e : M → J → ℝ) :
    inst.IsFeasible e =
      ((∀ i j, ¬ inst.avail i j → e i j = 0) ∧
        (∀ j, inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j) ∧
        (∀ j, ∀ i ∈ inst.availableIntervals j, 0 ≤ e i j) ∧
        (∀ j, ∀ i ∈ inst.availableIntervals j, e i j ≤ inst.maxRate j)) := rfl
theorem isFeasible_iff (e : M → J → ℝ) :
    inst.IsFeasible e ↔
      (∀ i j, ¬ inst.avail i j → e i j = 0) ∧
        (∀ j, inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j) ∧
        (∀ j, ∀ i ∈ inst.availableIntervals j, 0 ≤ e i j) ∧
        (∀ j, ∀ i ∈ inst.availableIntervals j, e i j ≤ inst.maxRate j) := Iff.rfl

/-- A tight feasible schedule: every job receives exactly its required energy `inst.energyReq j`. -/
def IsTightSchedule (e : M → J → ℝ) : Prop :=
  inst.IsFeasible e ∧ ∀ j, ∑ i ∈ inst.availableIntervals j, e i j = inst.energyReq j

theorem isTightSchedule_def (e : M → J → ℝ) :
    inst.IsTightSchedule e =
      (inst.IsFeasible e ∧ ∀ j, ∑ i ∈ inst.availableIntervals j, e i j = inst.energyReq j) := rfl
theorem isTightSchedule_iff (e : M → J → ℝ) :
    inst.IsTightSchedule e ↔
      inst.IsFeasible e ∧ ∀ j, ∑ i ∈ inst.availableIntervals j, e i j = inst.energyReq j := Iff.rfl

/-- A grid-capacity feasible schedule: feasible for `inst` and respecting `inst.aggLoad e i ≤ cap i`
in every interval `i`. -/
def IsCapFeasible [Fintype J] (cap : M → ℝ) (e : M → J → ℝ) : Prop :=
  inst.IsFeasible e ∧ ∀ i, inst.aggLoad e i ≤ cap i

theorem isCapFeasible_def [Fintype J] (cap : M → ℝ) (e : M → J → ℝ) :
    inst.IsCapFeasible cap e = (inst.IsFeasible e ∧ ∀ i, inst.aggLoad e i ≤ cap i) := rfl
theorem isCapFeasible_iff [Fintype J] (cap : M → ℝ) (e : M → J → ℝ) :
    inst.IsCapFeasible cap e ↔ inst.IsFeasible e ∧ ∀ i, inst.aggLoad e i ≤ cap i := Iff.rfl

/-- The set of feasible charging schedules for `inst`. -/
def feasibleSet : Set (M → J → ℝ) := {e | inst.IsFeasible e}
theorem feasibleSet_def : inst.feasibleSet = {e | inst.IsFeasible e} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff (e : M → J → ℝ) :
    e ∈ inst.feasibleSet ↔ inst.IsFeasible e := Iff.rfl

/-- The set of tight feasible charging schedules for `inst`. -/
def tightSet : Set (M → J → ℝ) := {e | inst.IsTightSchedule e}
theorem tightSet_def : inst.tightSet = {e | inst.IsTightSchedule e} := rfl
@[simp, grind =] theorem mem_tightSet_iff (e : M → J → ℝ) :
    e ∈ inst.tightSet ↔ inst.IsTightSchedule e := Iff.rfl

/-- The set of feasible charging schedules satisfying global interval capacity bounds `cap`. -/
def capFeasibleSet [Fintype J] (cap : M → ℝ) : Set (M → J → ℝ) := {e | inst.IsCapFeasible cap e}
theorem capFeasibleSet_def [Fintype J] (cap : M → ℝ) :
    inst.capFeasibleSet cap = {e | inst.IsCapFeasible cap e} := rfl
@[simp, grind =] theorem mem_capFeasibleSet_iff [Fintype J] (cap : M → ℝ) (e : M → J → ℝ) :
    e ∈ inst.capFeasibleSet cap ↔ inst.IsCapFeasible cap e := Iff.rfl

/-- Every tight schedule is feasible. -/
theorem tightSet_subset_feasibleSet : inst.tightSet ⊆ inst.feasibleSet := fun _ h ↦ h.1

/-- Every capacity-feasible schedule is feasible. -/
theorem capFeasibleSet_subset_feasibleSet [Fintype J] (cap : M → ℝ) :
    inst.capFeasibleSet cap ⊆ inst.feasibleSet := fun _ h ↦ h.1

end Predicates

namespace IsFeasible

variable {inst : ChargingInstance M J} {e : M → J → ℝ}

/-- A feasible schedule assigns zero energy whenever job `j` is unavailable in interval `i`. -/
theorem zero_of_not_avail (hf : inst.IsFeasible e) {i : M} {j : J} (h : ¬ inst.avail i j) :
    e i j = 0 := hf.1 i j h

/-- A feasible schedule meets or exceeds `inst.energyReq j` over `inst.availableIntervals j`. -/
theorem energyReq_le_sum (hf : inst.IsFeasible e) (j : J) :
    inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j := hf.2.1 j

/-- A feasible schedule assigns nonnegative energy on every available interval. -/
theorem nonneg_of_avail (hf : inst.IsFeasible e) {i : M} {j : J} (h : inst.avail i j) :
    0 ≤ e i j := hf.2.2.1 j i (inst.mem_availableIntervals_iff.2 h)

/-- Pointwise nonnegativity `0 ≤ e i j` of a feasible schedule across all intervals and jobs. -/
theorem nonneg (hf : inst.IsFeasible e) (i : M) (j : J) : 0 ≤ e i j := by
  classical by_cases h : inst.avail i j
  · exact hf.nonneg_of_avail h
  · rw [hf.zero_of_not_avail h]

/-- A feasible schedule respects `inst.maxRate j` on every available interval. -/
theorem le_maxRate_of_avail (hf : inst.IsFeasible e) {i : M} {j : J} (h : inst.avail i j) :
    e i j ≤ inst.maxRate j := hf.2.2.2 j i (inst.mem_availableIntervals_iff.2 h)

/-- Aggregated interval load `inst.aggLoad e i` is nonnegative for any feasible schedule `e`. -/
theorem aggLoad_nonneg [Fintype J] (hf : inst.IsFeasible e) (i : M) : 0 ≤ inst.aggLoad e i :=
  Finset.sum_nonneg fun j _ ↦ hf.nonneg i j

end IsFeasible

namespace IsTightSchedule

/-- Every tight schedule is feasible. -/
theorem isFeasible {inst : ChargingInstance M J} {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) : inst.IsFeasible e := ht.1

/-- A tight schedule delivers exactly `inst.energyReq j` over `inst.availableIntervals j`. -/
theorem sum_eq_energyReq {inst : ChargingInstance M J} {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) (j : J) :
    ∑ i ∈ inst.availableIntervals j, e i j = inst.energyReq j := ht.2 j

end IsTightSchedule

namespace IsCapFeasible

/-- Every capacity-feasible schedule is feasible. -/
theorem isFeasible [Fintype J] {inst : ChargingInstance M J} {cap : M → ℝ}
    {e : M → J → ℝ} (hc : inst.IsCapFeasible cap e) : inst.IsFeasible e := hc.1

/-- A `cap`-feasible schedule satisfies `inst.aggLoad e i ≤ cap i` in every interval `i`. -/
theorem aggLoad_le [Fintype J] {inst : ChargingInstance M J} {cap : M → ℝ}
    {e : M → J → ℝ} (hc : inst.IsCapFeasible cap e) (i : M) : inst.aggLoad e i ≤ cap i := hc.2 i

end IsCapFeasible

end Feasibility

end Schedule

end ChargingInstance

/-! ### Objective functions and evaluation metrics -/

section Objectives

variable {M : Type*} [Fintype M]

/-- Total $\mathrm{CO}_2$ emissions $C(s) = \sum_{i \in \mathcal{M}} s(i) \mathrm{CO}_2(i)$
of an aggregated power profile `s` under emission factors `co2`. -/
def co2Cost (co2 s : M → ℝ) : ℝ := ∑ i : M, s i * co2 i

section

variable (co2 : M → ℝ)

theorem co2Cost_def : co2Cost co2 = fun s ↦ ∑ i : M, s i * co2 i := rfl
@[simp, grind =] theorem co2Cost_apply (s : M → ℝ) : co2Cost co2 s = ∑ i : M, s i * co2 i := rfl
theorem co2Cost_zero : co2Cost co2 0 = 0 := by simp
theorem co2Cost_add (s₁ s₂ : M → ℝ) : co2Cost co2 (s₁ + s₂) = co2Cost co2 s₁ + co2Cost co2 s₂ := by
  simp [add_mul, Finset.sum_add_distrib]
theorem co2Cost_sub (s₁ s₂ : M → ℝ) : co2Cost co2 (s₁ - s₂) = co2Cost co2 s₁ - co2Cost co2 s₂ := by
  simp [sub_mul, Finset.sum_sub_distrib]
theorem co2Cost_smul (c : ℝ) (s : M → ℝ) : co2Cost co2 (c • s) = c * co2Cost co2 s := by
  simp [mul_assoc, Finset.mul_sum]

end

/-- Nonnegativity of `co2Cost` when both emission factors and loads are nonnegative. -/
theorem co2Cost_nonneg {co2 s : M → ℝ} (hco2 : ∀ i, 0 ≤ co2 i) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ co2Cost co2 s := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) (hco2 i)

/-- Monotonicity of `co2Cost` under nonnegative emission factors. -/
theorem co2Cost_mono {co2 s₁ s₂ : M → ℝ} (hco2 : ∀ i, 0 ≤ co2 i) (hs : ∀ i, s₁ i ≤ s₂ i) :
    co2Cost co2 s₁ ≤ co2Cost co2 s₂ :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs i) (hco2 i)

/-- Sum-of-squares flatness objective $F(s) = \sum_{i \in \mathcal{M}} s(i)^2$. -/
def flatnessObj (s : M → ℝ) : ℝ := ∑ i : M, s i ^ 2
theorem flatnessObj_def : (flatnessObj : (M → ℝ) → ℝ) = fun s ↦ ∑ i : M, s i ^ 2 := rfl
@[simp, grind =] theorem flatnessObj_apply (s : M → ℝ) : flatnessObj s = ∑ i : M, s i ^ 2 := rfl
theorem flatnessObj_zero : flatnessObj (0 : M → ℝ) = 0 := by simp
theorem flatnessObj_neg (s : M → ℝ) : flatnessObj (-s) = flatnessObj s := by simp
theorem flatnessObj_smul (c : ℝ) (s : M → ℝ) :
    flatnessObj (c • s) = c ^ 2 * flatnessObj s := by simp [mul_pow, Finset.mul_sum]

/-- Nonnegativity of `flatnessObj`. -/
theorem flatnessObj_nonneg (s : M → ℝ) : 0 ≤ flatnessObj s :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i)

/-- Weighted multi-objective $W(s, w_c, w_f) = w_c C(s) + w_f F(s)$. -/
def weightedObj (wC wF : ℝ) (co2 s : M → ℝ) : ℝ := wC * co2Cost co2 s + wF * flatnessObj s

section

variable (wC wF : ℝ) (co2 : M → ℝ)

theorem weightedObj_def :
    weightedObj wC wF co2 = fun s ↦ wC * co2Cost co2 s + wF * flatnessObj s := rfl
@[simp, grind =] theorem weightedObj_apply (s : M → ℝ) :
    weightedObj wC wF co2 s = wC * co2Cost co2 s + wF * flatnessObj s := rfl
theorem weightedObj_zero : weightedObj wC wF co2 0 = 0 := by simp

end

/-- Nonnegativity of `weightedObj` under nonnegative weights, emission factors, and loads. -/
theorem weightedObj_nonneg {wC wF : ℝ} {co2 s : M → ℝ}
    (hwC : 0 ≤ wC) (hwF : 0 ≤ wF) (hco2 : ∀ i, 0 ≤ co2 i) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ weightedObj wC wF co2 s :=
  add_nonneg (mul_nonneg hwC (co2Cost_nonneg hco2 hs)) (mul_nonneg hwF (flatnessObj_nonneg s))

/-- Shifted sum-of-squares objective $F(s + b) = \sum_{i \in \mathcal{M}} (s(i) + b(i))^2$
used when reducing weighted minimization to profile flattening with a baseload `b`. -/
def shiftedFlatnessObj (b s : M → ℝ) : ℝ := flatnessObj fun i ↦ s i + b i
theorem shiftedFlatnessObj_def (b : M → ℝ) :
    shiftedFlatnessObj b = fun s ↦ flatnessObj fun i ↦ s i + b i := rfl
@[simp, grind =] theorem shiftedFlatnessObj_apply (b s : M → ℝ) :
    shiftedFlatnessObj b s = flatnessObj fun i ↦ s i + b i := rfl
theorem shiftedFlatnessObj_zero_left (s : M → ℝ) : shiftedFlatnessObj 0 s = flatnessObj s := by simp
theorem shiftedFlatnessObj_zero_right (b : M → ℝ) : shiftedFlatnessObj b 0 = flatnessObj b := by
  simp

/-- Nonnegativity of `shiftedFlatnessObj`. -/
theorem shiftedFlatnessObj_nonneg (b s : M → ℝ) : 0 ≤ shiftedFlatnessObj b s :=
  flatnessObj_nonneg _

section Peak

variable [Nonempty M]

/-- Peak power metric $P(s) = \max_{i \in \mathcal{M}} s(i) / |M_i|$ for interval lengths `len`. -/
noncomputable def peakPower (len s : M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ s i / len i

section

variable (len : M → ℝ)

theorem peakPower_def :
    peakPower len = fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ s i / len i := rfl
@[simp, grind =] theorem peakPower_apply (s : M → ℝ) :
    peakPower len s = Finset.univ.sup' Finset.univ_nonempty fun i ↦ s i / len i := rfl
/-- Every interval's average power `s i / len i` is bounded above by `peakPower len s`. -/
theorem le_peakPower (s : M → ℝ) (i : M) : s i / len i ≤ peakPower len s :=
  Finset.le_sup' (fun k ↦ s k / len k) (Finset.mem_univ i)
theorem peakPower_le_iff (s : M → ℝ) (r : ℝ) :
    peakPower len s ≤ r ↔ ∀ i, s i / len i ≤ r := by simp [Finset.sup'_le_iff]

/-- Subadditivity of `peakPower`. -/
theorem peakPower_add_le (s₁ s₂ : M → ℝ) :
    peakPower len (s₁ + s₂) ≤ peakPower len s₁ + peakPower len s₂ := by
  rw [peakPower_le_iff]; intro i; rw [Pi.add_apply, add_div]
  exact add_le_add (le_peakPower len s₁ i) (le_peakPower len s₂ i)

/-- Positive homogeneity of `peakPower` under nonnegative scaling. -/
theorem peakPower_smul_of_nonneg (s : M → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    peakPower len (c • s) = c * peakPower len s := by
  apply le_antisymm
  · rw [peakPower_le_iff]; intro i; rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_peakPower len s i) hc
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k ↦ s k / len k
    have hj' : peakPower len s = s j / len j := hj
    rw [hj', ← mul_div_assoc]
    simpa [Pi.smul_apply, smul_eq_mul] using le_peakPower len (c • s) j

end

/-- Multiplication form of `peakPower_le_iff` when all interval lengths are strictly positive. -/
theorem peakPower_le_iff_mul {len : M → ℝ} (hlen : ∀ i, 0 < len i) (s : M → ℝ) (r : ℝ) :
    peakPower len s ≤ r ↔ ∀ i, s i ≤ r * len i := by
  rw [peakPower_le_iff]; exact forall_congr' fun i ↦ div_le_iff₀ (hlen i)

/-- Nonnegativity of `peakPower` for nonnegative loads and positive interval lengths. -/
theorem peakPower_nonneg {len s : M → ℝ} (hlen : ∀ i, 0 < len i) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ peakPower len s := by
  obtain ⟨i⟩ := ‹Nonempty M›; exact (div_nonneg (hs i) (hlen i).le).trans (le_peakPower len s i)

/-- Monotonicity of `peakPower` for positive interval lengths. -/
theorem peakPower_mono {len s₁ s₂ : M → ℝ} (hlen : ∀ i, 0 < len i) (hs : ∀ i, s₁ i ≤ s₂ i) :
    peakPower len s₁ ≤ peakPower len s₂ := by
  rw [peakPower_le_iff]; intro i
  exact (div_le_div_of_nonneg_right (hs i) (hlen i).le).trans (le_peakPower len s₂ i)

/-- Peak power metric $\max_{i \in \mathcal{M}} s(i)$ specialized to unit-sized intervals. -/
def unitPeakPower (s : M → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty s
theorem unitPeakPower_def :
    (unitPeakPower : (M → ℝ) → ℝ) = fun s ↦ Finset.univ.sup' Finset.univ_nonempty s := rfl
@[simp, grind =] theorem unitPeakPower_apply (s : M → ℝ) :
    unitPeakPower s = Finset.univ.sup' Finset.univ_nonempty s := rfl

/-- Every interval's load `s i` is bounded above by `unitPeakPower s`. -/
theorem le_unitPeakPower (s : M → ℝ) (i : M) : s i ≤ unitPeakPower s :=
  Finset.le_sup' s (Finset.mem_univ i)
theorem unitPeakPower_le_iff (s : M → ℝ) (r : ℝ) :
    unitPeakPower s ≤ r ↔ ∀ i, s i ≤ r := by simp [Finset.sup'_le_iff]

/-- Unit peak power coincides with `peakPower` for constant unit interval lengths `fun _ ↦ 1`. -/
theorem unitPeakPower_eq_peakPower_one (s : M → ℝ) :
    unitPeakPower s = peakPower (fun _ ↦ 1) s := by simp

/-- Nonnegativity of `unitPeakPower` for nonnegative loads. -/
theorem unitPeakPower_nonneg {s : M → ℝ} (hs : ∀ i, 0 ≤ s i) : 0 ≤ unitPeakPower s := by
  obtain ⟨i⟩ := ‹Nonempty M›; exact (hs i).trans (le_unitPeakPower s i)

/-- Subadditivity of `unitPeakPower`. -/
theorem unitPeakPower_add_le (s₁ s₂ : M → ℝ) :
    unitPeakPower (s₁ + s₂) ≤ unitPeakPower s₁ + unitPeakPower s₂ := by
  rw [unitPeakPower_le_iff]; intro i
  exact add_le_add (le_unitPeakPower s₁ i) (le_unitPeakPower s₂ i)

/-- Positive homogeneity of `unitPeakPower` under nonnegative scaling. -/
theorem unitPeakPower_smul_of_nonneg (s : M → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    unitPeakPower (c • s) = c * unitPeakPower s := by
  rw [unitPeakPower_eq_peakPower_one, unitPeakPower_eq_peakPower_one]
  exact peakPower_smul_of_nonneg (fun _ ↦ 1) s hc

/-- Monotonicity of `unitPeakPower`. -/
theorem unitPeakPower_mono {s₁ s₂ : M → ℝ} (hs : ∀ i, s₁ i ≤ s₂ i) :
    unitPeakPower s₁ ≤ unitPeakPower s₂ := by
  rw [unitPeakPower_le_iff]; intro i; exact (hs i).trans (le_unitPeakPower s₂ i)

end Peak

end Objectives

/-! ### Minimum-cost flow network carrier -/

section FlowNetwork

/-- Vertices of the minimum-cost flow network: source $v_0$, job nodes $j \in \mathcal{J}$,
interval nodes $M_i$ ($i \in \mathcal{M}$), and sink $v_t$. -/
inductive FlowVertex (J M : Type*) where
  /-- Source vertex $v_0$. -/
  | source
  /-- Job vertex for $j \in \mathcal{J}$. -/
  | job (j : J)
  /-- Interval vertex for $M_i$ ($i \in \mathcal{M}$). -/
  | interval (i : M)
  /-- Sink vertex $v_t$. -/
  | sink
  deriving DecidableEq

namespace FlowVertex

/-- Equivalence identifying `FlowVertex J M` with `Unit ⊕ J ⊕ M ⊕ Unit`. -/
def equivSum (J M : Type*) : FlowVertex J M ≃ Unit ⊕ J ⊕ M ⊕ Unit where
  toFun
    | .source => Sum.inl ()
    | .job j => Sum.inr (Sum.inl j)
    | .interval i => Sum.inr (Sum.inr (Sum.inl i))
    | .sink => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl j) => .job j
    | Sum.inr (Sum.inr (Sum.inl i)) => .interval i
    | Sum.inr (Sum.inr (Sum.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | j | i | ⟨⟩ <;> rfl

@[simp, grind =] theorem equivSum_source (J M : Type*) : equivSum J M .source = Sum.inl () := rfl
@[simp, grind =] theorem equivSum_job (J M : Type*) (j : J) :
    equivSum J M (.job j) = Sum.inr (Sum.inl j) := rfl
@[simp, grind =] theorem equivSum_interval (J M : Type*) (i : M) :
    equivSum J M (.interval i) = Sum.inr (Sum.inr (Sum.inl i)) := rfl
@[simp, grind =] theorem equivSum_sink (J M : Type*) :
    equivSum J M .sink = Sum.inr (Sum.inr (Sum.inr ())) := rfl

/-- `Fintype` instance on `FlowVertex J M` induced by `Fintype J` and `Fintype M`. -/
instance instFintype {J M : Type*} [Fintype J] [Fintype M] : Fintype (FlowVertex J M) :=
  Fintype.ofEquiv _ (equivSum J M).symm

end FlowVertex

/-- Directed edges of the minimum-cost flow network induced by availability `avail : M → J → Prop`:
`source → job j`, `job j → interval i` (when `avail i j`), and `interval i → sink`. -/
inductive FlowHom {M J : Type*} (avail : M → J → Prop) :
    FlowVertex J M → FlowVertex J M → Type _ where
  /-- Edge from source $v_0$ to job node $j$. -/
  | sourceToJob (j : J) : FlowHom avail .source (.job j)
  /-- Edge from job node $j$ to interval node $M_i$ whenever `avail i j`. -/
  | jobToInterval {j : J} {i : M} (h : avail i j) : FlowHom avail (.job j) (.interval i)
  /-- Edge from interval node $M_i$ to sink $v_t$. -/
  | intervalToSink (i : M) : FlowHom avail (.interval i) .sink

namespace FlowHom

/-- Every vertex pair carries at most one edge in `FlowHom avail`. -/
instance instSubsingleton {M J : Type*} {avail : M → J → Prop}
    {u v : FlowVertex J M} : Subsingleton (FlowHom avail u v) where
  allEq a b := by cases a <;> cases b <;> rfl

/-- `Fintype` instance on `FlowHom avail u v` via `Subsingleton`. -/
noncomputable instance instFintype {M J : Type*} {avail : M → J → Prop}
    {u v : FlowVertex J M} : Fintype (FlowHom avail u v) := Fintype.ofFinite _

/-- Unique edge from `.source` to `.job j`. -/
instance instUniqueSourceToJob {M J : Type*} {avail : M → J → Prop} (j : J) :
    Unique (FlowHom avail .source (.job j)) where
  default := .sourceToJob j
  uniq a := Subsingleton.elim a (.sourceToJob j)

/-- Unique edge from `.interval i` to `.sink`. -/
instance instUniqueIntervalToSink {M J : Type*} {avail : M → J → Prop} (i : M) :
    Unique (FlowHom avail (.interval i) .sink) where
  default := .intervalToSink i
  uniq a := Subsingleton.elim a (.intervalToSink i)

end FlowHom

section

variable {M J : Type*}

/-- Edge capacities on `FlowHom inst.avail`: `inst.energyReq j` on source-to-job edges,
`inst.maxRate j` on job-to-interval edges, and `g i` on interval-to-sink edges. -/
def flowCap (inst : ChargingInstance M J) (g : M → ℝ) :
    TauCeti.Assignment (FlowHom inst.avail) ℝ
  | _, _, .sourceToJob j => inst.energyReq j
  | _, _, .jobToInterval (j := j) _ => inst.maxRate j
  | _, _, .intervalToSink i => g i

section

variable (inst : ChargingInstance M J) (g : M → ℝ)

@[simp, grind =] theorem flowCap_sourceToJob (j : J) :
    flowCap inst g (.sourceToJob j) = inst.energyReq j := rfl
@[simp, grind =] theorem flowCap_jobToInterval {j : J} {i : M} (h : inst.avail i j) :
    flowCap inst g (.jobToInterval h) = inst.maxRate j := rfl
@[simp, grind =] theorem flowCap_intervalToSink (i : M) :
    flowCap inst g (.intervalToSink i) = g i := rfl

end

/-- Nonnegativity of `flowCap` when job demands, charging rates, and sink bounds are
nonnegative. -/
theorem flowCap_nonneg {inst : ChargingInstance M J} {g : M → ℝ}
    (he : ∀ j, 0 ≤ inst.energyReq j) (hr : ∀ j, 0 ≤ inst.maxRate j) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ flowCap inst g := by
  intro u v e; cases e with
  | sourceToJob j => exact he j
  | jobToInterval _ => exact hr _
  | intervalToSink i => exact hg i

/-- Explicit finite uncapacitated sink bound $\sum_{j \in J(i)} \ell_j$ at interval `i`,
capturing the $g_i = \infty$ regime without changing feasible flows. -/
noncomputable def uncapSinkBound [Fintype J] (inst : ChargingInstance M J) (i : M) : ℝ :=
  ∑ j ∈ inst.availableJobs i, inst.maxRate j

theorem uncapSinkBound_def [Fintype J] (inst : ChargingInstance M J) :
    uncapSinkBound inst = fun i ↦ ∑ j ∈ inst.availableJobs i, inst.maxRate j := rfl
theorem uncapSinkBound_apply [Fintype J] (inst : ChargingInstance M J) (i : M) :
    uncapSinkBound inst i = ∑ j ∈ inst.availableJobs i, inst.maxRate j := rfl

/-- Nonnegativity of `uncapSinkBound` under nonnegative charging rates. -/
theorem uncapSinkBound_nonneg [Fintype J] {inst : ChargingInstance M J}
    (hr : ∀ j, 0 ≤ inst.maxRate j) (i : M) : 0 ≤ uncapSinkBound inst i :=
  Finset.sum_nonneg fun j _ ↦ hr j

/-- Any feasible schedule respects `uncapSinkBound` in every interval. -/
theorem ChargingInstance.IsFeasible.aggLoad_le_uncapSinkBound [Fintype M] [Fintype J]
    {inst : ChargingInstance M J} {e : M → J → ℝ} (hf : inst.IsFeasible e) (i : M) :
    inst.aggLoad e i ≤ uncapSinkBound inst i := by
  rw [ChargingInstance.aggLoad_apply, uncapSinkBound_apply]
  exact Finset.sum_le_sum fun j hj ↦ hf.le_maxRate_of_avail (inst.mem_availableJobs_iff.1 hj)

/-- Edge costs on `FlowHom avail`: `co2 i` on each interval-to-sink edge `interval i → sink`,
and `0` on source-to-job and job-to-interval edges. -/
def flowCost {avail : M → J → Prop} (co2 : M → ℝ) : TauCeti.Assignment (FlowHom avail) ℝ
  | _, _, .sourceToJob _ => 0
  | _, _, .jobToInterval _ => 0
  | _, _, .intervalToSink i => co2 i

section

variable {avail : M → J → Prop} (co2 : M → ℝ)

@[simp, grind =] theorem flowCost_sourceToJob (j : J) :
    flowCost (avail := avail) co2 (.sourceToJob j) = 0 := rfl
@[simp, grind =] theorem flowCost_jobToInterval {j : J} {i : M} (h : avail i j) :
    flowCost (avail := avail) co2 (.jobToInterval h) = 0 := rfl
@[simp, grind =] theorem flowCost_intervalToSink (i : M) :
    flowCost (avail := avail) co2 (.intervalToSink i) = co2 i := rfl

end

/-- Nonnegativity of `flowCost` under nonnegative emission factors. -/
theorem flowCost_nonneg {avail : M → J → Prop} {co2 : M → ℝ} (hco2 : ∀ i, 0 ≤ co2 i) :
    0 ≤ flowCost (avail := avail) co2 := by
  intro u v e; cases e with
  | sourceToJob _ => exact le_rfl
  | jobToInterval _ => exact le_rfl
  | intervalToSink i => exact hco2 i

end

end FlowNetwork

/-! ### Bipartite bus-to-line matching carrier -/

section DepotMatching

/-- An arriving bus at the depot with arrival time and energy needed to reach full charge. -/
@[ext]
structure BusArrival where
  /-- Evening arrival time at the charging site. -/
  arrival : ℝ
  /-- Energy required to charge the bus battery to 100% state of charge. -/
  energyReq : ℝ

/-- A next-day bus line characterized by its departure/start time. -/
@[ext]
structure BusLine where
  /-- Scheduled start time of the next-day line. -/
  startTime : ℝ

section

variable {B L : Type*} (rate : ℝ) (buses : B → BusArrival) (lines : L → BusLine)

/-- Bipartite bus-to-line compatibility graph on `B ⊕ L`: an edge connects bus `b` (`Sum.inl b`)
and next-day line `l` (`Sum.inr l`) when `b` arrives no later than `l`'s start time and has
sufficient dwell time to charge `(buses b).energyReq` at charging power `rate`. -/
def depotCompatGraph : SimpleGraph (B ⊕ L) where
  Adj
    | .inl b, .inr l =>
      (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival)
    | .inr l, .inl b =>
      (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Characterization of adjacency in `depotCompatGraph`. -/
theorem depotCompatGraph_adj (u v : B ⊕ L) :
    (depotCompatGraph rate buses lines).Adj u v ↔
      (∃ b l, u = .inl b ∧ v = .inr l ∧ (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival)) ∨
      (∃ b l, u = .inr l ∧ v = .inl b ∧ (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival)) := by
  cases u <;> cases v <;> simp [depotCompatGraph]

@[simp, grind =] theorem depotCompatGraph_adj_inl_inr (b : B) (l : L) :
    (depotCompatGraph rate buses lines).Adj (.inl b) (.inr l) ↔
      (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival) := Iff.rfl
@[simp, grind =] theorem depotCompatGraph_adj_inr_inl (l : L) (b : B) :
    (depotCompatGraph rate buses lines).Adj (.inr l) (.inl b) ↔
      (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival) := Iff.rfl
@[simp, grind =] theorem depotCompatGraph_adj_inl_inl (b₁ b₂ : B) :
    (depotCompatGraph rate buses lines).Adj (.inl b₁) (.inl b₂) ↔ False := Iff.rfl
@[simp, grind =] theorem depotCompatGraph_adj_inr_inr (l₁ l₂ : L) :
    (depotCompatGraph rate buses lines).Adj (.inr l₁) (.inr l₂) ↔ False := Iff.rfl

/-- `depotCompatGraph` is a subgraph of `completeBipartiteGraph B L`. -/
theorem depotCompatGraph_le_completeBipartiteGraph :
    depotCompatGraph rate buses lines ≤ completeBipartiteGraph B L := by
  intro u v huv; cases u <;> cases v <;> simp_all

end

/-- When `0 < rate` and `(buses b).energyReq ≥ 0`, bus-line compatibility is equivalent to
`(buses b).arrival + (buses b).energyReq / rate ≤ (lines l).startTime`. -/
theorem depotCompatGraph_adj_inl_inr_iff_div {B L : Type*} {rate : ℝ} (hr : 0 < rate)
    (buses : B → BusArrival) (lines : L → BusLine) {b : B}
    (he : 0 ≤ (buses b).energyReq) (l : L) :
    (depotCompatGraph rate buses lines).Adj (.inl b) (.inr l) ↔
      (buses b).arrival + (buses b).energyReq / rate ≤ (lines l).startTime := by
  rw [depotCompatGraph_adj_inl_inr]
  have hdiv : 0 ≤ (buses b).energyReq / rate := div_nonneg he hr.le
  constructor
  · rintro ⟨_, hmul⟩; have := (div_le_iff₀' hr).2 hmul; linarith
  · intro hsum
    have harr : (buses b).arrival ≤ (lines l).startTime := by linarith
    refine ⟨harr, (div_le_iff₀' hr).1 ?_⟩; linarith

end DepotMatching

end Papers.arxiv_2504_06078
