module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
"Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses", arXiv:2504.06078 (v1,
submitted 2025-04-08), https://arxiv.org/abs/2504.06078. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical models, equivalences, and properties translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Network.MinCostFlow
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2504_06078.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Minimum-Cost Flow Reduction and Carbon-Optimal Charging Schedules

Equivalence between tight deterministic electric bus charging schedules and source-saturating
`s`–`t` network flows on `FlowHom`, cost preservation between `co2Cost` and `assignmentCost`,
demand-tightening reduction from arbitrary feasible schedules to tight schedules, compact
attainment of optimal schedules, and Klein cycle / node-potential optimality characterizations
(`arXiv:2504.06078v1`).

## Main declarations

- **Schedule–flow bijection (`\label{sec:method:obj:cotwo}`, `\label{fig:mincostflowNetwork}`)**:
  `scheduleAssignment`, `scheduleToFlow`, `flowToSchedule`, `flowToSchedule_sourceToJob_eq`,
  `flowToSchedule_isTightSchedule`, `flowToSchedule_isCapFeasible`,
  `tightCapScheduleEquivFlow`, `tightScheduleEquivFlow`.
- **Cost identity and minimum-cost flow equivalence (`\label{eq:costobjectiveDiscretized}`)**:
  `assignmentCost_scheduleAssignment`, `assignmentCost_flowToSchedule`,
  `isMinOn_co2Cost_tightCap_iff_isMinCost`, `isMinOn_co2Cost_tightSet_iff_isMinCost`,
  `isMinCost_scheduleToFlow_tfae`, `klein_isMinCost_scheduleToFlow_tfae`.
- **Tightening reduction and compact attainment (`\label{eq:busMIP}`)**:
  `tightenSchedule`, `tightenSchedule_isTightSchedule`, `tightenSchedule_isCapFeasible`,
  `co2Cost_tightenSchedule_le`, `flatnessObj_tightenSchedule_le`,
  `shiftedFlatnessObj_tightenSchedule_le`, `weightedObj_tightenSchedule_le`,
  `peakPower_tightenSchedule_le`, `isMinOn_co2Cost_feasibleSet_iff_tightSet`,
  `isCompact_tightSet`, `isCompact_tightCapSet`, `exists_isMinOn_co2Cost_feasibleSet`.
- **Carbon-steering witness**: `flowWitnessJobs`, `flowWitnessInstance`, `flowWitnessOptSched`,
  `flowWitnessSuboptSched`, `flowWitness_isMinCost_and_strict`.

## Source correspondence

Corresponds to `main.tex` (Section 2.A.1):
- `\label{eq:busMIP}`–`\label{eq:busMIPspeedlimit}`: `tightenSchedule`,
  `tightenSchedule_isTightSchedule`, `isCompact_tightSet`, `exists_isMinOn_co2Cost_feasibleSet`.
- `\label{sec:method:obj:cotwo}`, `\label{eq:costobjectiveDiscretized}`,
  `\label{fig:mincostflowNetwork}`: `scheduleToFlow`, `flowToSchedule`,
  `tightCapScheduleEquivFlow`, `tightScheduleEquivFlow`, `assignmentCost_flowToSchedule`,
  `isMinOn_co2Cost_tightCap_iff_isMinCost`, `isMinOn_co2Cost_feasibleSet_iff_tightSet`,
  `isMinCost_scheduleToFlow_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06078

/-! ### Arrow assignments and conservation on the charging flow network -/

section FlowBijection

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Arrow assignment on `FlowHom inst.avail` induced by a schedule `e : M → J → ℝ`:
total job energy `∑ i ∈ inst.availableIntervals j, e i j` on `source → job j`,
scheduled energy `e i j` on `job j → interval i`, and aggregated load `inst.aggLoad e i` on
`interval i → sink`. -/
noncomputable def scheduleAssignment (inst : ChargingInstance M J) (e : M → J → ℝ) :
    TauCeti.Assignment (FlowHom inst.avail) ℝ
  | _, _, .sourceToJob j => ∑ i ∈ inst.availableIntervals j, e i j
  | _, _, .jobToInterval (j := j) (i := i) _ => e i j
  | _, _, .intervalToSink i => inst.aggLoad e i

section

variable (inst : ChargingInstance M J) (e : M → J → ℝ)

@[simp, grind =] theorem scheduleAssignment_sourceToJob (j : J) :
    scheduleAssignment inst e (.sourceToJob j) = ∑ i ∈ inst.availableIntervals j, e i j := rfl

@[simp, grind =] theorem scheduleAssignment_jobToInterval {j : J} {i : M} (h : inst.avail i j) :
    scheduleAssignment inst e (.jobToInterval h) = e i j := rfl

@[simp, grind =] theorem scheduleAssignment_intervalToSink (i : M) :
    scheduleAssignment inst e (.intervalToSink i) = inst.aggLoad e i := rfl

end

private lemma sum_in_source {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail w .source, f a) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ by nomatch a

private lemma sum_out_sink {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail .sink w, f a) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ by nomatch a

private lemma sum_out_source {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail .source w, f a) = ∑ j : J, f (.sourceToJob j) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image FlowVertex.job))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_unique]; rfl
  · exact fun w _ hw ↦ Finset.sum_eq_zero fun a _ ↦ by
      cases a; exact False.elim (hw (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))

private lemma sum_in_sink {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail w .sink, f a) = ∑ i : M, f (.intervalToSink i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image FlowVertex.interval))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_unique]; rfl
  · exact fun w _ hw ↦ Finset.sum_eq_zero fun a _ ↦ by
      cases a; exact False.elim (hw (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))

private lemma sum_in_job {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ)
    (j : J) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail w (.job j), f a) = f (.sourceToJob j) := by
  rw [Fintype.sum_eq_single FlowVertex.source]
  · rw [Fintype.sum_unique]; rfl
  · exact fun w hw ↦ Finset.sum_eq_zero fun a _ ↦ by cases a; exact False.elim (hw rfl)

private lemma sum_out_interval {avail : M → J → Prop} (f : TauCeti.Assignment (FlowHom avail) ℝ)
    (i : M) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom avail (.interval i) w, f a) = f (.intervalToSink i) := by
  rw [Fintype.sum_eq_single FlowVertex.sink]
  · rw [Fintype.sum_unique]; rfl
  · exact fun w hw ↦ Finset.sum_eq_zero fun a _ ↦ by cases a; exact False.elim (hw rfl)

private lemma sum_hom_jobToInterval {M' J' : Type*} (inst : ChargingInstance M' J')
    (f : TauCeti.Assignment (FlowHom inst.avail) ℝ) (j : J') (i : M') :
    (∑ a : FlowHom inst.avail (.job j) (.interval i), f a) =
      by classical exact if h : inst.avail i j then f (FlowHom.jobToInterval h) else 0 := by
  classical
  split_ifs with h
  · exact Fintype.sum_eq_single (FlowHom.jobToInterval h) fun a ha ↦
      False.elim (ha (Subsingleton.elim a _))
  · exact Finset.sum_eq_zero fun a _ ↦ by cases a with | jobToInterval ha => exact False.elim (h ha)

private lemma sum_out_job (inst : ChargingInstance M J)
    (f : TauCeti.Assignment (FlowHom inst.avail) ℝ) (j : J) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom inst.avail (.job j) w, f a) =
      ∑ i ∈ inst.availableIntervals j,
        by classical exact if h : inst.avail i j then f (FlowHom.jobToInterval h) else 0 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image FlowVertex.interval))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    simp_rw [sum_hom_jobToInterval, inst.availableIntervals_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : inst.avail i j <;> simp [h]
  · exact fun w _ hw ↦ Finset.sum_eq_zero fun a _ ↦ by
      cases a; exact False.elim (hw (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))

private lemma sum_in_interval (inst : ChargingInstance M J)
    (f : TauCeti.Assignment (FlowHom inst.avail) ℝ) (i : M) :
    (∑ w : FlowVertex J M, ∑ a : FlowHom inst.avail w (.interval i), f a) =
      ∑ j ∈ inst.availableJobs i,
        by classical exact if h : inst.avail i j then f (FlowHom.jobToInterval h) else 0 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image FlowVertex.job))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    simp_rw [sum_hom_jobToInterval, inst.availableJobs_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : inst.avail i j <;> simp [h]
  · exact fun w _ hw ↦ Finset.sum_eq_zero fun a _ ↦ by
      cases a; exact False.elim (hw (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))

/-- Excess of `scheduleAssignment inst e` at `.sink` equals `∑ i, inst.aggLoad e i`. -/
theorem excessAt_scheduleAssignment_sink (inst : ChargingInstance M J) (e : M → J → ℝ) :
    TauCeti.excessAt (scheduleAssignment inst e) .sink = ∑ i : M, inst.aggLoad e i := by
  rw [TauCeti.excessAt_def, sum_in_sink, sum_out_sink, sub_zero]; rfl

/-- Excess of `scheduleAssignment inst e` vanishes at every intermediate vertex. -/
theorem excessAt_scheduleAssignment_conserve (inst : ChargingInstance M J) (e : M → J → ℝ)
    (v : FlowVertex J M) (hvs : v ≠ .source) (hvt : v ≠ .sink) :
    TauCeti.excessAt (scheduleAssignment inst e) v = 0 := by
  cases v with
  | source => exact False.elim (hvs rfl)
  | sink => exact False.elim (hvt rfl)
  | job j =>
    rw [TauCeti.excessAt_def, sum_in_job, sum_out_job, scheduleAssignment_sourceToJob]
    have hsum : (∑ i ∈ inst.availableIntervals j,
        by classical exact if h : inst.avail i j then
          scheduleAssignment inst e (FlowHom.jobToInterval h) else 0) =
        ∑ i ∈ inst.availableIntervals j, e i j :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hav := inst.mem_availableIntervals_iff.1 hi; classical simp [hav]
    rw [hsum, sub_self]
  | interval i =>
    rw [TauCeti.excessAt_def, sum_in_interval, sum_out_interval, scheduleAssignment_intervalToSink,
      inst.aggLoad_apply]
    have hsum : (∑ j ∈ inst.availableJobs i,
        by classical exact if h : inst.avail i j then
          scheduleAssignment inst e (FlowHom.jobToInterval h) else 0) =
        ∑ j ∈ inst.availableJobs i, e i j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hav := inst.mem_availableJobs_iff.1 hj; classical simp [hav]
    rw [hsum, sub_self]

/-- Map a tight capacity-feasible schedule `e` to an ordinary `source`–`sink` flow on
`flowCap inst g` of value `∑ j, inst.energyReq j`. -/
noncomputable def scheduleToFlow {inst : ChargingInstance M J} {g : M → ℝ} {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    TauCeti.Flow (flowCap inst g) .source .sink where
  toFun := scheduleAssignment inst e
  mem_Icc := by
    refine ⟨fun u v a ↦ ?_, fun u v a ↦ ?_⟩
    · cases a with
      | sourceToJob j =>
        simpa using Finset.sum_nonneg fun i _ ↦ ht.isFeasible.nonneg i j
      | jobToInterval h => exact ht.isFeasible.nonneg_of_avail h
      | intervalToSink i => exact ht.isFeasible.aggLoad_nonneg i
    · cases a with
      | sourceToJob j => simp [ht.sum_eq_energyReq j]
      | jobToInterval h => exact ht.isFeasible.le_maxRate_of_avail h
      | intervalToSink i => exact hc.aggLoad_le i
  conserve := excessAt_scheduleAssignment_conserve inst e
  excessAt_sink_nonneg := by
    rw [excessAt_scheduleAssignment_sink]
    exact Finset.sum_nonneg fun i _ ↦ ht.isFeasible.aggLoad_nonneg i

@[simp, grind =] theorem scheduleToFlow_toFun {inst : ChargingInstance M J} {g : M → ℝ}
    {e : M → J → ℝ} (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    (scheduleToFlow ht hc).toFun = scheduleAssignment inst e := rfl

/-- The flow value `(scheduleToFlow ht hc).val` equals total energy demand
`∑ j, inst.energyReq j`. -/
@[simp, grind =] theorem scheduleToFlow_val {inst : ChargingInstance M J} {g : M → ℝ}
    {e : M → J → ℝ} (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    (scheduleToFlow ht hc).val = ∑ j : J, inst.energyReq j := by
  rw [TauCeti.BoundedFlow.val_def, scheduleToFlow_toFun, excessAt_scheduleAssignment_sink,
    inst.sum_aggLoad_eq_sum_availableIntervals]
  exact Finset.sum_congr rfl fun j _ ↦ ht.sum_eq_energyReq j

/-- Extract the charging schedule `e : M → J → ℝ` from a flow on `FlowHom inst.avail` by reading
the flow along `job j → interval i` arrows (and `0` where unavailable). -/
noncomputable def flowToSchedule {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) : M → J → ℝ := by
  classical exact fun i j ↦ if h : inst.avail i j then f.toFun (.jobToInterval h) else 0

theorem flowToSchedule_def {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) :
    flowToSchedule f =
      by classical exact fun i j ↦ if h : inst.avail i j then f.toFun (.jobToInterval h) else 0 :=
  rfl

@[simp, grind =] theorem flowToSchedule_of_avail {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) {i : M} {j : J} (h : inst.avail i j) :
    flowToSchedule f i j = f.toFun (.jobToInterval h) := by
  classical simp [flowToSchedule, h]

@[simp, grind =] theorem flowToSchedule_of_not_avail {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) {i : M} {j : J} (h : ¬ inst.avail i j) :
    flowToSchedule f i j = 0 := by
  classical simp [flowToSchedule, h]

/-- Flow conservation at `.job j` equates incoming source flow with scheduled energy for `j`. -/
theorem flow_sourceToJob_eq_sum_flowToSchedule {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) (j : J) :
    f.toFun (.sourceToJob j) = ∑ i ∈ inst.availableIntervals j, flowToSchedule f i j := by
  have hcons := f.conserve (.job j) (fun h ↦ by nomatch h) (fun h ↦ by nomatch h)
  rw [TauCeti.excessAt_def, sum_in_job, sum_out_job, sub_eq_zero] at hcons
  exact hcons.trans (Finset.sum_congr rfl fun i hi ↦ by
    have hav := inst.mem_availableIntervals_iff.1 hi
    classical simp [flowToSchedule, hav])

/-- Flow conservation at `.interval i` equates outgoing sink flow with `inst.aggLoad`. -/
theorem flow_intervalToSink_eq_aggLoad {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) (i : M) :
    f.toFun (.intervalToSink i) = inst.aggLoad (flowToSchedule f) i := by
  have hcons := f.conserve (.interval i) (fun h ↦ by nomatch h) (fun h ↦ by nomatch h)
  rw [TauCeti.excessAt_def, sum_in_interval, sum_out_interval, sub_eq_zero] at hcons
  rw [← hcons, inst.aggLoad_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hav := inst.mem_availableJobs_iff.1 hj
  classical simp [flowToSchedule, hav]

/-- The value of any flow `f` on `flowCap inst g` equals `∑ j, f.toFun (.sourceToJob j)`. -/
theorem flow_val_eq_sum_sourceToJob {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) :
    f.val = ∑ j : J, f.toFun (.sourceToJob j) := by
  have hsrc := f.toBoundedFlow.excessAt_source
  rw [TauCeti.excessAt_def, sum_in_source, sum_out_source, zero_sub, neg_inj] at hsrc
  exact hsrc.symm

/-- Any flow `f` on `flowCap inst g` has value bounded above by `∑ j, inst.energyReq j`. -/
theorem flow_val_le_sum_energyReq {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) :
    f.val ≤ ∑ j : J, inst.energyReq j := by
  rw [flow_val_eq_sum_sourceToJob]
  exact Finset.sum_le_sum fun j _ ↦ f.le_upper (.sourceToJob j)

/-- A flow `f` of value `∑ j, inst.energyReq j` saturates every source-to-job edge. -/
theorem flowToSchedule_sourceToJob_eq {inst : ChargingInstance M J} {g : M → ℝ}
    {f : TauCeti.Flow (flowCap inst g) .source .sink}
    (hval : f.val = ∑ j : J, inst.energyReq j) (j : J) :
    f.toFun (.sourceToJob j) = inst.energyReq j := by
  have hsum : ∑ k : J, f.toFun (.sourceToJob k) = ∑ k : J, inst.energyReq k :=
    (flow_val_eq_sum_sourceToJob f).symm.trans hval
  have hall := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ f.le_upper (.sourceToJob k))).1 hsum
  exact hall j (Finset.mem_univ j)

/-- Every flow `f` of value `∑ j, inst.energyReq j` induces a tight schedule `flowToSchedule f`. -/
theorem flowToSchedule_isTightSchedule {inst : ChargingInstance M J} {g : M → ℝ}
    {f : TauCeti.Flow (flowCap inst g) .source .sink}
    (hval : f.val = ∑ j : J, inst.energyReq j) :
    inst.IsTightSchedule (flowToSchedule f) := by
  have hsat : ∀ j, ∑ i ∈ inst.availableIntervals j, flowToSchedule f i j = inst.energyReq j :=
    fun j ↦ (flow_sourceToJob_eq_sum_flowToSchedule f j).symm.trans
      (flowToSchedule_sourceToJob_eq hval j)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hsat⟩
  · intro i j hna
    exact flowToSchedule_of_not_avail f hna
  · intro j
    exact (hsat j).ge
  · intro j i hi
    rw [flowToSchedule_of_avail f (inst.mem_availableIntervals_iff.1 hi)]
    exact f.nonneg _
  · intro j i hi
    rw [flowToSchedule_of_avail f (inst.mem_availableIntervals_iff.1 hi)]
    exact f.le_upper (.jobToInterval _)

/-- Every flow `f` of value `∑ j, inst.energyReq j` induces a `g`-capacity-feasible schedule. -/
theorem flowToSchedule_isCapFeasible {inst : ChargingInstance M J} {g : M → ℝ}
    {f : TauCeti.Flow (flowCap inst g) .source .sink}
    (hval : f.val = ∑ j : J, inst.energyReq j) :
    inst.IsCapFeasible g (flowToSchedule f) := by
  refine ⟨(flowToSchedule_isTightSchedule hval).isFeasible, fun i ↦ ?_⟩
  rw [← flow_intervalToSink_eq_aggLoad f i]
  exact f.le_upper (.intervalToSink i)

/-- Reconstructing `scheduleAssignment` from `flowToSchedule` recovers any saturating flow. -/
theorem scheduleAssignment_flowToSchedule {inst : ChargingInstance M J} {g : M → ℝ}
    (f : TauCeti.Flow (flowCap inst g) .source .sink) :
    scheduleAssignment inst (flowToSchedule f) = f.toFun := by
  ext u v a
  cases a with
  | sourceToJob j =>
    simpa using (flow_sourceToJob_eq_sum_flowToSchedule f j).symm
  | jobToInterval h =>
    simp [h]
  | intervalToSink i =>
    simpa using (flow_intervalToSink_eq_aggLoad f i).symm

/-- Bijection between tight `g`-capacity-feasible schedules and ordinary `source`–`sink` flows of
value `∑ j, inst.energyReq j` on `flowCap inst g`. -/
noncomputable def tightCapScheduleEquivFlow (inst : ChargingInstance M J) (g : M → ℝ) :
    {e : M → J → ℝ // inst.IsTightSchedule e ∧ inst.IsCapFeasible g e} ≃
      {f : TauCeti.Flow (flowCap inst g) .source .sink //
        f.val = ∑ j : J, inst.energyReq j} where
  toFun e := ⟨scheduleToFlow e.2.1 e.2.2, scheduleToFlow_val e.2.1 e.2.2⟩
  invFun f := ⟨flowToSchedule f.1, flowToSchedule_isTightSchedule f.2,
    flowToSchedule_isCapFeasible f.2⟩
  left_inv e := by
    ext i j
    classical
    by_cases h : inst.avail i j
    · simp [h]
    · simp [h, e.2.1.isFeasible.zero_of_not_avail h]
  right_inv f := by
    ext u v a
    exact congrArg (fun φ ↦ φ a) (scheduleAssignment_flowToSchedule f.1)

@[simp, grind =] theorem tightCapScheduleEquivFlow_apply (inst : ChargingInstance M J) (g : M → ℝ)
    (e : {e : M → J → ℝ // inst.IsTightSchedule e ∧ inst.IsCapFeasible g e}) :
    ((tightCapScheduleEquivFlow inst g e).1 : TauCeti.Flow (flowCap inst g) .source .sink) =
      scheduleToFlow e.2.1 e.2.2 := rfl

@[simp, grind =] theorem tightCapScheduleEquivFlow_symm_apply (inst : ChargingInstance M J)
    (g : M → ℝ)
    (f : {f : TauCeti.Flow (flowCap inst g) .source .sink //
      f.val = ∑ j : J, inst.energyReq j}) :
    ((tightCapScheduleEquivFlow inst g).symm f).1 = flowToSchedule f.1 := rfl

/-- Uncapacitated schedule–flow bijection (`g = uncapSinkBound inst`), modeling unbounded sink
capacities without altering the set of tight schedules. -/
noncomputable def tightScheduleEquivFlow (inst : ChargingInstance M J) :
    {e : M → J → ℝ // inst.IsTightSchedule e} ≃
      {f : TauCeti.Flow (flowCap inst (uncapSinkBound inst)) .source .sink //
        f.val = ∑ j : J, inst.energyReq j} :=
  (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun ht ↦ ⟨ht, ht.isFeasible, ht.isFeasible.aggLoad_le_uncapSinkBound⟩, And.left⟩).trans
      (tightCapScheduleEquivFlow inst (uncapSinkBound inst))

@[simp, grind =] theorem tightScheduleEquivFlow_apply (inst : ChargingInstance M J)
    (e : {e : M → J → ℝ // inst.IsTightSchedule e}) :
    ((tightScheduleEquivFlow inst e).1 :
      TauCeti.Flow (flowCap inst (uncapSinkBound inst)) .source .sink) =
      scheduleToFlow e.2 ⟨e.2.isFeasible, e.2.isFeasible.aggLoad_le_uncapSinkBound⟩ := rfl

@[simp, grind =] theorem tightScheduleEquivFlow_symm_apply (inst : ChargingInstance M J)
    (f : {f : TauCeti.Flow (flowCap inst (uncapSinkBound inst)) .source .sink //
      f.val = ∑ j : J, inst.energyReq j}) :
    ((tightScheduleEquivFlow inst).symm f).1 = flowToSchedule f.1 := rfl

end FlowBijection

/-! ### Flow cost identity and minimum-cost flow optimality -/

section FlowCostOptimality

variable {M J : Type*} [Fintype M] [Fintype J]

/-- For any arrow assignment `f` on `FlowHom avail`, its `assignmentCost` under `flowCost co2`
equals `∑ i, f (.intervalToSink i) * co2 i`. -/
theorem assignmentCost_flowCost {avail : M → J → Prop} (co2 : M → ℝ)
    (f : TauCeti.Assignment (FlowHom avail) ℝ) :
    TauCeti.assignmentCost (flowCost (avail := avail) co2) f =
      ∑ i : M, f (.intervalToSink i) * co2 i := by
  classical
  rw [TauCeti.assignmentCost_def]
  have hzero : ∀ u v : FlowVertex J M, v ≠ .sink →
      (∑ a : FlowHom avail u v, f a • flowCost (avail := avail) co2 a) = 0 := by
    intro u v hv
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    cases a with
    | sourceToJob _ => simp
    | jobToInterval _ => simp
    | intervalToSink _ => exact False.elim (hv rfl)
  have hsum_v : ∀ u : FlowVertex J M,
      (∑ v : FlowVertex J M, ∑ a : FlowHom avail u v, f a • flowCost (avail := avail) co2 a) =
        ∑ a : FlowHom avail u .sink, f a • flowCost (avail := avail) co2 a :=
    fun u ↦ Fintype.sum_eq_single FlowVertex.sink (hzero u)
  simp_rw [hsum_v]
  have hsub : (Finset.univ.image FlowVertex.interval : Finset (FlowVertex J M)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_unique, Subsingleton.elim default (.intervalToSink i)]
    simp [smul_eq_mul]
  · intro u _ hu
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    cases a with
    | intervalToSink i =>
      exact False.elim (hu (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))

/-- The flow cost of `scheduleAssignment inst e` equals the $\mathrm{CO}_2$ emissions objective
`co2Cost co2 (inst.aggLoad e)`. -/
@[simp, grind =] theorem assignmentCost_scheduleAssignment (inst : ChargingInstance M J)
    (co2 : M → ℝ) (e : M → J → ℝ) :
    TauCeti.assignmentCost (flowCost (avail := inst.avail) co2) (scheduleAssignment inst e) =
      co2Cost co2 (inst.aggLoad e) := by
  rw [assignmentCost_flowCost, co2Cost_apply]
  rfl

/-- The flow cost of any flow `f` on `flowCap inst g` equals the $\mathrm{CO}_2$ emissions of its
extracted schedule `flowToSchedule f`. -/
@[simp, grind =] theorem assignmentCost_flowToSchedule {inst : ChargingInstance M J} {g : M → ℝ}
    (co2 : M → ℝ) (f : TauCeti.Flow (flowCap inst g) .source .sink) :
    TauCeti.assignmentCost (flowCost (avail := inst.avail) co2) f.toFun =
      co2Cost co2 (inst.aggLoad (flowToSchedule f)) := by
  rw [← scheduleAssignment_flowToSchedule f, assignmentCost_scheduleAssignment]

/-- Minimizing `co2Cost co2 ∘ inst.aggLoad` on `inst.tightSet ∩ inst.capFeasibleSet g` is
equivalent to `TauCeti.Flow.IsMinCost` for `scheduleToFlow`. -/
theorem isMinOn_co2Cost_tightCap_iff_isMinCost {inst : ChargingInstance M J} {g : M → ℝ}
    (co2 : M → ℝ) {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e'))
        (inst.tightSet ∩ inst.capFeasibleSet g) e ↔
      (scheduleToFlow ht hc).IsMinCost (flowCost (avail := inst.avail) co2) := by
  rw [isMinOn_iff, TauCeti.Flow.isMinCost_iff]
  constructor
  · intro hmin f hfval
    have hfval' : f.val = ∑ j : J, inst.energyReq j :=
      hfval.trans (scheduleToFlow_val ht hc)
    have hmem : flowToSchedule f ∈ inst.tightSet ∩ inst.capFeasibleSet g :=
      ⟨flowToSchedule_isTightSchedule hfval', flowToSchedule_isCapFeasible hfval'⟩
    have hle := hmin (flowToSchedule f) hmem
    rwa [← assignmentCost_scheduleAssignment inst co2 e, ← scheduleToFlow_toFun ht hc,
      ← assignmentCost_flowToSchedule co2 f] at hle
  · intro hmin e' hmem
    have ht' : inst.IsTightSchedule e' := hmem.1
    have hc' : inst.IsCapFeasible g e' := hmem.2
    have hval : (scheduleToFlow ht' hc').val = (scheduleToFlow ht hc).val :=
      (scheduleToFlow_val ht' hc').trans (scheduleToFlow_val ht hc).symm
    have hle := hmin (scheduleToFlow ht' hc') hval
    rwa [scheduleToFlow_toFun, scheduleToFlow_toFun, assignmentCost_scheduleAssignment,
      assignmentCost_scheduleAssignment] at hle

/-- Uncapacitated minimum-cost flow characterization: minimizing `co2Cost` over `inst.tightSet`
is equivalent to `TauCeti.Flow.IsMinCost` on `flowCap inst (uncapSinkBound inst)`. -/
theorem isMinOn_co2Cost_tightSet_iff_isMinCost {inst : ChargingInstance M J} (co2 : M → ℝ)
    {e : M → J → ℝ} (ht : inst.IsTightSchedule e) :
    IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) inst.tightSet e ↔
      (scheduleToFlow ht ⟨ht.isFeasible, ht.isFeasible.aggLoad_le_uncapSinkBound⟩).IsMinCost
        (flowCost (avail := inst.avail) co2) := by
  have hset : inst.tightSet = inst.tightSet ∩ inst.capFeasibleSet (uncapSinkBound inst) := by
    ext e'
    exact ⟨fun h ↦ ⟨h, h.isFeasible, h.isFeasible.aggLoad_le_uncapSinkBound⟩, And.left⟩
  rw [hset]
  exact isMinOn_co2Cost_tightCap_iff_isMinCost co2 ht
    ⟨ht.isFeasible, ht.isFeasible.aggLoad_le_uncapSinkBound⟩

/-- Four-way optimality equivalence (`List.TFAE`) connecting schedule $\mathrm{CO}_2$-optimality,
`TauCeti.Flow.IsMinCost`, absence of negative-cost residual cycles, and node-potential
complementary slackness. -/
theorem isMinCost_scheduleToFlow_tfae {inst : ChargingInstance M J} {g : M → ℝ}
    (co2 : M → ℝ) {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    [IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e'))
       (inst.tightSet ∩ inst.capFeasibleSet g) e,
     (scheduleToFlow ht hc).IsMinCost (flowCost (avail := inst.avail) co2),
     ∀ v (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom (FlowHom inst.avail)) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows,
         0 < TauCeti.residualCapacity 0 (flowCap inst g) (scheduleToFlow ht hc).toFun a.2.2) →
         0 ≤ TauCeti.walkCost (TauCeti.residualCost (flowCost (avail := inst.avail) co2)) γ,
     ∃ π : FlowVertex J M → ℝ,
       TauCeti.IsComplementarySlack 0 (flowCap inst g) (flowCost (avail := inst.avail) co2)
         (scheduleToFlow ht hc).toFun π].TFAE := by
  have hmain := (scheduleToFlow ht hc).tfae_isMinCost (flowCost (avail := inst.avail) co2)
  tfae_have 1 ↔ 2 := isMinOn_co2Cost_tightCap_iff_isMinCost co2 ht hc
  tfae_have 2 ↔ 3 := hmain.out 1 2
  tfae_have 2 ↔ 4 := hmain.out 1 4
  tfae_finish

/-- Klein's residual-cycle optimality equivalence (`List.TFAE`) for `scheduleToFlow`. -/
theorem klein_isMinCost_scheduleToFlow_tfae {inst : ChargingInstance M J} {g : M → ℝ}
    (co2 : M → ℝ) {e : M → J → ℝ}
    (ht : inst.IsTightSchedule e) (hc : inst.IsCapFeasible g e) :
    [IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e'))
       (inst.tightSet ∩ inst.capFeasibleSet g) e,
     ∀ v (p : TauCeti.ArrowWalk
       (TauCeti.PositiveHom
         (TauCeti.residualCapacity 0 (flowCap inst g) (scheduleToFlow ht hc).toFun)) v v),
       0 ≤ TauCeti.walkCost
         (TauCeti.residualCost (flowCost (avail := inst.avail) co2)) p.coePositive,
     ∀ v (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom (FlowHom inst.avail)) v v), γ.IsCycle →
       (∀ a ∈ γ.arrows,
         0 < TauCeti.residualCapacity 0 (flowCap inst g) (scheduleToFlow ht hc).toFun a.2.2) →
         0 ≤ TauCeti.walkCost
           (TauCeti.residualCost (flowCost (avail := inst.avail) co2)) γ].TFAE := by
  have hklein := (scheduleToFlow ht hc).klein_isMinCost_tfae (flowCost (avail := inst.avail) co2)
  tfae_have 1 ↔ 2 :=
    (isMinOn_co2Cost_tightCap_iff_isMinCost co2 ht hc).trans (hklein.out 1 2)
  tfae_have 1 ↔ 3 :=
    (isMinOn_co2Cost_tightCap_iff_isMinCost co2 ht hc).trans (hklein.out 1 3)
  tfae_finish

end FlowCostOptimality

/-! ### Demand-tightening reduction and compact attainment -/

section TighteningAndAttainment

variable {M J : Type*} [Fintype M]

/-- Scale each job's scheduled energy down to match `inst.energyReq j` exactly:
if `∑ i ∈ inst.availableIntervals j, e i j = 0` set `0`, else multiply job `j`'s column by
`inst.energyReq j / ∑ i ∈ inst.availableIntervals j, e i j`. -/
noncomputable def tightenSchedule (inst : ChargingInstance M J) (e : M → J → ℝ) : M → J → ℝ := by
  classical
  exact fun i j ↦
    let tot := ∑ k ∈ inst.availableIntervals j, e k j
    if tot = 0 then 0 else (inst.energyReq j / tot) * e i j

theorem tightenSchedule_def (inst : ChargingInstance M J) (e : M → J → ℝ) :
    tightenSchedule inst e = by
      classical
      exact fun i j ↦
        let tot := ∑ k ∈ inst.availableIntervals j, e k j
        if tot = 0 then 0 else (inst.energyReq j / tot) * e i j := rfl

/-- Pointwise bounds `0 ≤ tightenSchedule inst e i j ≤ e i j` for any feasible schedule `e`
when all job energy requirements are nonnegative. -/
theorem tightenSchedule_bounds {inst : ChargingInstance M J} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hf : inst.IsFeasible e) (i : M) (j : J) :
    0 ≤ tightenSchedule inst e i j ∧ tightenSchedule inst e i j ≤ e i j := by
  classical
  dsimp only [tightenSchedule]
  set tot := ∑ k ∈ inst.availableIntervals j, e k j
  have htot_nonneg : 0 ≤ tot := Finset.sum_nonneg fun k _ ↦ hf.nonneg k j
  split_ifs with hzero
  · exact ⟨le_rfl, hf.nonneg i j⟩
  · have htot_pos : 0 < tot := lt_of_le_of_ne htot_nonneg (Ne.symm hzero)
    have hratio_nonneg : 0 ≤ inst.energyReq j / tot := div_nonneg (hreq j) htot_pos.le
    have hratio_le_one : inst.energyReq j / tot ≤ 1 :=
      (div_le_one htot_pos).2 (hf.energyReq_le_sum j)
    refine ⟨mul_nonneg hratio_nonneg (hf.nonneg i j), ?_⟩
    calc
      (inst.energyReq j / tot) * e i j ≤ 1 * e i j :=
        mul_le_mul_of_nonneg_right hratio_le_one (hf.nonneg i j)
      _ = e i j := one_mul _

/-- For `0 ≤ inst.energyReq`, `tightenSchedule inst e` is a tight feasible schedule whenever `e`
is feasible. -/
theorem tightenSchedule_isTightSchedule {inst : ChargingInstance M J} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hf : inst.IsFeasible e) :
    inst.IsTightSchedule (tightenSchedule inst e) := by
  have hsum_eq : ∀ j,
      ∑ i ∈ inst.availableIntervals j, tightenSchedule inst e i j = inst.energyReq j := by
    intro j
    classical
    dsimp only [tightenSchedule]
    set tot := ∑ k ∈ inst.availableIntervals j, e k j
    split_ifs with hzero
    · rw [Finset.sum_const_zero]
      exact le_antisymm (hreq j) (hzero ▸ hf.energyReq_le_sum j)
    · rw [← Finset.mul_sum]
      exact div_mul_cancel₀ (inst.energyReq j) hzero
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hsum_eq⟩
  · intro i j hna
    classical
    dsimp only [tightenSchedule]
    rw [hf.zero_of_not_avail hna, mul_zero, ite_self]
  · intro j
    exact (hsum_eq j).ge
  · intro j i _
    exact (tightenSchedule_bounds hreq hf i j).1
  · intro j i hi
    exact (tightenSchedule_bounds hreq hf i j).2.trans
      (hf.le_maxRate_of_avail (inst.mem_availableIntervals_iff.1 hi))

/-- `tightenSchedule` lowers or preserves aggregated load in every interval. -/
theorem aggLoad_tightenSchedule_le [Fintype J] {inst : ChargingInstance M J} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hf : inst.IsFeasible e) (i : M) :
    inst.aggLoad (tightenSchedule inst e) i ≤ inst.aggLoad e i :=
  inst.aggLoad_mono fun j _ ↦ (tightenSchedule_bounds hreq hf i j).2

/-- `tightenSchedule` preserves `IsCapFeasible` under nonnegative job demands. -/
theorem tightenSchedule_isCapFeasible [Fintype J] {inst : ChargingInstance M J} {g : M → ℝ}
    {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hc : inst.IsCapFeasible g e) :
    inst.IsCapFeasible g (tightenSchedule inst e) :=
  ⟨(tightenSchedule_isTightSchedule hreq hc.isFeasible).isFeasible,
    fun i ↦ (aggLoad_tightenSchedule_le hreq hc.isFeasible i).trans (hc.aggLoad_le i)⟩

/-- Tightening a feasible schedule does not increase `co2Cost` when `co2 ≥ 0` and
`energyReq ≥ 0`. -/
theorem co2Cost_tightenSchedule_le [Fintype J] {inst : ChargingInstance M J} {co2 : M → ℝ}
    {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hco2 : ∀ i, 0 ≤ co2 i)
    (hf : inst.IsFeasible e) :
    co2Cost co2 (inst.aggLoad (tightenSchedule inst e)) ≤ co2Cost co2 (inst.aggLoad e) :=
  co2Cost_mono hco2 (aggLoad_tightenSchedule_le hreq hf)

/-- Tightening a feasible schedule does not increase `flatnessObj` when `energyReq ≥ 0`. -/
theorem flatnessObj_tightenSchedule_le [Fintype J] {inst : ChargingInstance M J} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hf : inst.IsFeasible e) :
    flatnessObj (inst.aggLoad (tightenSchedule inst e)) ≤ flatnessObj (inst.aggLoad e) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := (tightenSchedule_isTightSchedule hreq hf).isFeasible.aggLoad_nonneg i
  have hle := aggLoad_tightenSchedule_le hreq hf i
  nlinarith

/-- Tightening a feasible schedule does not increase `shiftedFlatnessObj b` when `b ≥ 0` and
`energyReq ≥ 0`. -/
theorem shiftedFlatnessObj_tightenSchedule_le [Fintype J] {inst : ChargingInstance M J}
    {b : M → ℝ} {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hb : ∀ i, 0 ≤ b i)
    (hf : inst.IsFeasible e) :
    shiftedFlatnessObj b (inst.aggLoad (tightenSchedule inst e)) ≤
      shiftedFlatnessObj b (inst.aggLoad e) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := (tightenSchedule_isTightSchedule hreq hf).isFeasible.aggLoad_nonneg i
  have hle := aggLoad_tightenSchedule_le hreq hf i
  have hbi := hb i
  dsimp only
  nlinarith

/-- Tightening a feasible schedule does not increase `weightedObj` when `wC, wF ≥ 0`, `co2 ≥ 0`,
and `energyReq ≥ 0`. -/
theorem weightedObj_tightenSchedule_le [Fintype J] {inst : ChargingInstance M J}
    {wC wF : ℝ} {co2 : M → ℝ} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hwC : 0 ≤ wC) (hwF : 0 ≤ wF) (hco2 : ∀ i, 0 ≤ co2 i)
    (hf : inst.IsFeasible e) :
    weightedObj wC wF co2 (inst.aggLoad (tightenSchedule inst e)) ≤
      weightedObj wC wF co2 (inst.aggLoad e) :=
  add_le_add (mul_le_mul_of_nonneg_left (co2Cost_tightenSchedule_le hreq hco2 hf) hwC)
    (mul_le_mul_of_nonneg_left (flatnessObj_tightenSchedule_le hreq hf) hwF)

/-- Tightening a feasible schedule does not increase `peakPower` when `len > 0` and
`energyReq ≥ 0`. -/
theorem peakPower_tightenSchedule_le [Nonempty M] [Fintype J] {inst : ChargingInstance M J}
    {len : M → ℝ} {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hlen : ∀ i, 0 < len i)
    (hf : inst.IsFeasible e) :
    peakPower len (inst.aggLoad (tightenSchedule inst e)) ≤ peakPower len (inst.aggLoad e) :=
  peakPower_mono hlen (aggLoad_tightenSchedule_le hreq hf)

/-- Under `energyReq ≥ 0` and `co2 ≥ 0`, a schedule minimizes `co2Cost` over all feasible
schedules (`inst.feasibleSet`) iff it minimizes `co2Cost` over `inst.tightSet` (equivalently,
when tight, induces a `TauCeti.Flow.IsMinCost` flow). -/
theorem isMinOn_co2Cost_feasibleSet_iff_tightSet [Fintype J] {inst : ChargingInstance M J}
    {co2 : M → ℝ} {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hco2 : ∀ i, 0 ≤ co2 i) :
    IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) inst.feasibleSet e ↔
      IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) inst.tightSet e := by
  refine ⟨fun h ↦ h.of_subset inst.tightSet_subset_feasibleSet, fun h e' he' ↦ ?_⟩
  exact (h (tightenSchedule_isTightSchedule hreq he')).trans
    (co2Cost_tightenSchedule_le hreq hco2 he')

/-- Under `energyReq ≥ 0` and `co2 ≥ 0`, a schedule minimizes `co2Cost` over
`inst.capFeasibleSet g` iff it minimizes `co2Cost` over `inst.tightSet ∩ inst.capFeasibleSet g`. -/
theorem isMinOn_co2Cost_capFeasibleSet_iff_tightCap [Fintype J] {inst : ChargingInstance M J}
    {g co2 : M → ℝ} {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j)
    (hco2 : ∀ i, 0 ≤ co2 i) :
    IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) (inst.capFeasibleSet g) e ↔
      IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e'))
        (inst.tightSet ∩ inst.capFeasibleSet g) e := by
  refine ⟨fun h ↦ h.of_subset Set.inter_subset_right, fun h e' he' ↦ ?_⟩
  exact (h ⟨tightenSchedule_isTightSchedule hreq he'.isFeasible,
    tightenSchedule_isCapFeasible hreq he'⟩).trans
      (co2Cost_tightenSchedule_le hreq hco2 he'.isFeasible)

/-- Feasibility is equivalent to tightness plus feasibility when `inst.feasibleSet.Nonempty` iff
`inst.tightSet.Nonempty` under `energyReq ≥ 0`. -/
theorem tightSet_nonempty_iff_feasibleSet_nonempty {inst : ChargingInstance M J}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) :
    inst.tightSet.Nonempty ↔ inst.feasibleSet.Nonempty :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e, he.isFeasible⟩,
    fun ⟨e, he⟩ ↦ ⟨tightenSchedule inst e, tightenSchedule_isTightSchedule hreq he⟩⟩

private lemma continuous_aggLoad {M' J' : Type*} [Fintype J'] (inst : ChargingInstance M' J')
    (i : M') : Continuous fun e : M' → J' → ℝ ↦ inst.aggLoad e i := by
  change Continuous fun e : M' → J' → ℝ ↦ ∑ j ∈ inst.availableJobs i, e i j
  exact continuous_finsetSum (inst.availableJobs i) fun j _ ↦
    (continuous_apply j).comp (continuous_apply i)

/-- Continuity of `fun e ↦ co2Cost co2 (inst.aggLoad e)` on `M → J → ℝ`. -/
theorem continuous_co2Cost_aggLoad [Fintype J] (inst : ChargingInstance M J) (co2 : M → ℝ) :
    Continuous fun e : M → J → ℝ ↦ co2Cost co2 (inst.aggLoad e) := by
  simpa [co2Cost_apply] using
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_aggLoad inst i).mul continuous_const

/-- Continuity of `fun e ↦ flatnessObj (inst.aggLoad e)` on `M → J → ℝ`. -/
theorem continuous_flatnessObj_aggLoad [Fintype J] (inst : ChargingInstance M J) :
    Continuous fun e : M → J → ℝ ↦ flatnessObj (inst.aggLoad e) := by
  simpa [flatnessObj_apply] using
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_aggLoad inst i).pow 2

/-- Continuity of `fun e ↦ shiftedFlatnessObj b (inst.aggLoad e)` on `M → J → ℝ`. -/
theorem continuous_shiftedFlatnessObj_aggLoad [Fintype J] (inst : ChargingInstance M J)
    (b : M → ℝ) :
    Continuous fun e : M → J → ℝ ↦ shiftedFlatnessObj b (inst.aggLoad e) := by
  simpa [shiftedFlatnessObj_apply, flatnessObj_apply] using
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_aggLoad inst i).add continuous_const).pow 2

/-- Continuity of `fun e ↦ weightedObj wC wF co2 (inst.aggLoad e)` on `M → J → ℝ`. -/
theorem continuous_weightedObj_aggLoad [Fintype J] (inst : ChargingInstance M J)
    (wC wF : ℝ) (co2 : M → ℝ) :
    Continuous fun e : M → J → ℝ ↦ weightedObj wC wF co2 (inst.aggLoad e) :=
  (continuous_const.mul (continuous_co2Cost_aggLoad inst co2)).add
    (continuous_const.mul (continuous_flatnessObj_aggLoad inst))

/-- `inst.feasibleSet` is a closed subset of `M → J → ℝ`. -/
theorem isClosed_feasibleSet (inst : ChargingInstance M J) :
    IsClosed inst.feasibleSet := by
  have heq : inst.feasibleSet =
      (⋂ (i : M) (j : J) (_ : ¬ inst.avail i j), {e : M → J → ℝ | e i j = 0}) ∩
      ((⋂ j : J, {e : M → J → ℝ |
          inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j}) ∩
       ((⋂ (j : J) (i ∈ inst.availableIntervals j), {e : M → J → ℝ | 0 ≤ e i j}) ∩
        (⋂ (j : J) (i ∈ inst.availableIntervals j),
          {e : M → J → ℝ | e i j ≤ inst.maxRate j}))) := by
    ext e
    simp [ChargingInstance.mem_feasibleSet_iff, ChargingInstance.isFeasible_iff]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  · exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply j).comp (continuous_apply i))
  · exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const

/-- `inst.tightSet` is compact in `M → J → ℝ`. -/
theorem isCompact_tightSet (inst : ChargingInstance M J) :
    IsCompact inst.tightSet := by
  classical
  let box : Set (M → J → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦
      Set.Icc 0 (if inst.avail i j then max 0 (inst.maxRate j) else 0)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : inst.tightSet ⊆ box := by
    intro e ht i _ j _
    refine ⟨ht.isFeasible.nonneg i j, ?_⟩
    by_cases h : inst.avail i j
    · simp only [h, ↓reduceIte]
      exact (ht.isFeasible.le_maxRate_of_avail h).trans (le_max_right 0 _)
    · simp [h, ht.isFeasible.zero_of_not_avail h]
  have hclosed : IsClosed inst.tightSet := by
    have heq : inst.tightSet =
        inst.feasibleSet ∩
          ⋂ j : J, {e : M → J → ℝ |
            ∑ i ∈ inst.availableIntervals j, e i j = inst.energyReq j} := by
      ext e
      simp [ChargingInstance.mem_tightSet_iff, ChargingInstance.isTightSchedule_iff]
    rw [heq]
    exact (isClosed_feasibleSet inst).inter (isClosed_iInter fun j ↦
      isClosed_eq
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply j).comp (continuous_apply i))
        continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- `inst.tightSet ∩ inst.capFeasibleSet g` is compact in `M → J → ℝ`. -/
theorem isCompact_tightCapSet [Fintype J] (inst : ChargingInstance M J) (g : M → ℝ) :
    IsCompact (inst.tightSet ∩ inst.capFeasibleSet g) := by
  have hclosed_cap : IsClosed (inst.capFeasibleSet g) := by
    have heq : inst.capFeasibleSet g =
        inst.feasibleSet ∩ ⋂ i : M, {e : M → J → ℝ | inst.aggLoad e i ≤ g i} := by
      ext e
      simp [ChargingInstance.mem_capFeasibleSet_iff, ChargingInstance.isCapFeasible_iff]
    rw [heq]
    exact (isClosed_feasibleSet inst).inter (isClosed_iInter fun i ↦
      isClosed_le (continuous_aggLoad inst i) continuous_const)
  exact (isCompact_tightSet inst).inter_right hclosed_cap

/-- Every nonempty feasible bus-charging instance with `energyReq ≥ 0` and `co2 ≥ 0` admits a
tight carbon-optimal schedule minimizing `co2Cost` over `inst.feasibleSet` and inducing a
minimum-cost flow on `flowCap inst (uncapSinkBound inst)`. -/
theorem exists_isMinOn_co2Cost_feasibleSet [Fintype J] {inst : ChargingInstance M J}
    {co2 : M → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) (hco2 : ∀ i, 0 ≤ co2 i)
    (hne : inst.feasibleSet.Nonempty) :
    ∃ e ∈ inst.tightSet,
      IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) inst.feasibleSet e ∧
      ∃ ht : inst.IsTightSchedule e,
        (scheduleToFlow ht ⟨ht.isFeasible, ht.isFeasible.aggLoad_le_uncapSinkBound⟩).IsMinCost
          (flowCost (avail := inst.avail) co2) := by
  have htne : inst.tightSet.Nonempty := (tightSet_nonempty_iff_feasibleSet_nonempty hreq).2 hne
  obtain ⟨e, he_mem, he_min⟩ :=
    (isCompact_tightSet inst).exists_isMinOn htne (continuous_co2Cost_aggLoad inst co2).continuousOn
  exact ⟨e, he_mem, (isMinOn_co2Cost_feasibleSet_iff_tightSet hreq hco2).2 he_min,
    he_mem, (isMinOn_co2Cost_tightSet_iff_isMinCost co2 he_mem).1 he_min⟩

end TighteningAndAttainment

/-! ### Carbon-steering witness for minimum-cost flow reduction -/

section Witness

/-- Concrete 2-bus job profile on 3 unit intervals `[0, 1]`, `[1, 2]`, `[2, 3]`:
bus `0` arrives at `0`, departs at `3`, needs `20` kWh at max rate `15` kW;
bus `1` arrives at `1`, departs at `3`, needs `10` kWh at max rate `15` kW. -/
def flowWitnessJobs : Fin 2 → ChargingJob
  | 0 => ⟨0, 3, 20, 15⟩
  | 1 => ⟨1, 3, 10, 15⟩

/-- Concrete 3-interval, 2-bus `ChargingInstance` constructed via `ChargingInstance.ofWindows`
and `unitWindow`. -/
def flowWitnessInstance : ChargingInstance (Fin 3) (Fin 2) :=
  ChargingInstance.ofWindows (fun i : Fin 3 ↦ unitWindow i.1) flowWitnessJobs

/-- Time-varying emission profile `(4, 1, 2)` across the 3 unit intervals (high night emissions at
interval `0`, low midday solar emissions at interval `1`, moderate evening emissions at `2`). -/
def flowWitnessCo2 : Fin 3 → ℝ
  | 0 => 4
  | 1 => 1
  | 2 => 2

/-- Carbon-optimal tight schedule for `flowWitnessInstance`: bus `0` charges `15` in interval `1`
and `5` in interval `2`; bus `1` charges `10` in interval `1`. -/
def flowWitnessOptSched : Fin 3 → Fin 2 → ℝ
  | 0, _ => 0
  | 1, 0 => 15
  | 1, 1 => 10
  | 2, 0 => 5
  | 2, 1 => 0

/-- Suboptimal greedy-style tight schedule for `flowWitnessInstance`: bus `0` charges `15` in
interval `0` and `5` in interval `1`; bus `1` charges `10` in interval `1`. -/
def flowWitnessSuboptSched : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 15
  | 0, 1 => 0
  | 1, 0 => 5
  | 1, 1 => 10
  | 2, _ => 0

private lemma flowWitness_avail_iff (i : Fin 3) (j : Fin 2) :
    flowWitnessInstance.avail i j ↔ (j = 0 ∨ (j = 1 ∧ i ≠ 0)) := by
  fin_cases i <;> fin_cases j <;>
    simp [flowWitnessInstance, flowWitnessJobs] <;> norm_num

private lemma flowWitness_sum_zero (e : Fin 3 → Fin 2 → ℝ) :
    (∑ i ∈ flowWitnessInstance.availableIntervals 0, e i 0) = e 0 0 + e 1 0 + e 2 0 := by
  simp [ChargingInstance.availableIntervals_def, Fin.sum_univ_three, flowWitness_avail_iff,
    add_assoc]

private lemma flowWitness_sum_one (e : Fin 3 → Fin 2 → ℝ) :
    (∑ i ∈ flowWitnessInstance.availableIntervals 1, e i 1) = e 1 1 + e 2 1 := by
  simp [ChargingInstance.availableIntervals_def, Finset.sum_filter, Fin.sum_univ_three,
    flowWitness_avail_iff]

private lemma flowWitness_aggLoad (e : Fin 3 → Fin 2 → ℝ) :
    flowWitnessInstance.aggLoad e 0 = e 0 0 ∧
      flowWitnessInstance.aggLoad e 1 = e 1 0 + e 1 1 ∧
      flowWitnessInstance.aggLoad e 2 = e 2 0 + e 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ChargingInstance.aggLoad_apply, ChargingInstance.availableJobs_def, Finset.sum_filter,
      Fin.sum_univ_two, flowWitness_avail_iff]

/-- `flowWitnessOptSched` is tight, induces a `TauCeti.Flow.IsMinCost` flow of total cost `35`,
minimizes `co2Cost` over all feasible schedules of `flowWitnessInstance`, and strictly beats the
valid tight schedule `flowWitnessSuboptSched` (cost `75`). -/
theorem flowWitness_isMinCost_and_strict :
    ∃ ht : flowWitnessInstance.IsTightSchedule flowWitnessOptSched,
      flowWitnessInstance.IsTightSchedule flowWitnessSuboptSched ∧
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad flowWitnessOptSched) = 35 ∧
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad flowWitnessSuboptSched) = 75 ∧
      IsMinOn (fun e ↦ co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad e))
        flowWitnessInstance.feasibleSet flowWitnessOptSched ∧
      (scheduleToFlow ht
        ⟨ht.isFeasible, ht.isFeasible.aggLoad_le_uncapSinkBound⟩).IsMinCost
          (flowCost (avail := flowWitnessInstance.avail) flowWitnessCo2) := by
  have ht_opt : flowWitnessInstance.IsTightSchedule flowWitnessOptSched := by
    have hsum : ∀ j, ∑ i ∈ flowWitnessInstance.availableIntervals j, flowWitnessOptSched i j =
        flowWitnessInstance.energyReq j := fun j ↦ by
      fin_cases j
      · change (∑ i ∈ flowWitnessInstance.availableIntervals 0, flowWitnessOptSched i 0) = _
        rw [flowWitness_sum_zero]; simp [flowWitnessInstance, flowWitnessJobs, flowWitnessOptSched]
        norm_num
      · change (∑ i ∈ flowWitnessInstance.availableIntervals 1, flowWitnessOptSched i 1) = _
        rw [flowWitness_sum_one]; simp [flowWitnessInstance, flowWitnessJobs, flowWitnessOptSched]
    refine ⟨⟨?_, fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro i j hna; rw [flowWitness_avail_iff] at hna
      fin_cases i <;> fin_cases j <;> simp_all [flowWitnessOptSched]
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [flowWitnessOptSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [flowWitnessInstance, flowWitnessJobs, flowWitnessOptSched] <;> norm_num
  have ht_sub : flowWitnessInstance.IsTightSchedule flowWitnessSuboptSched := by
    have hsum : ∀ j, ∑ i ∈ flowWitnessInstance.availableIntervals j, flowWitnessSuboptSched i j =
        flowWitnessInstance.energyReq j := fun j ↦ by
      fin_cases j
      · change (∑ i ∈ flowWitnessInstance.availableIntervals 0, flowWitnessSuboptSched i 0) = _
        rw [flowWitness_sum_zero]
        simp [flowWitnessInstance, flowWitnessJobs, flowWitnessSuboptSched]; norm_num
      · change (∑ i ∈ flowWitnessInstance.availableIntervals 1, flowWitnessSuboptSched i 1) = _
        rw [flowWitness_sum_one]
        simp [flowWitnessInstance, flowWitnessJobs, flowWitnessSuboptSched]
    refine ⟨⟨?_, fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro i j hna; rw [flowWitness_avail_iff] at hna
      fin_cases i <;> fin_cases j <;> simp_all [flowWitnessSuboptSched]
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [flowWitnessSuboptSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [flowWitnessInstance, flowWitnessJobs, flowWitnessSuboptSched] <;> norm_num
  have hce : ∀ e : Fin 3 → Fin 2 → ℝ,
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad e) =
        4 * e 0 0 + (e 1 0 + e 1 1) + 2 * (e 2 0 + e 2 1) := by
    intro e
    obtain ⟨ha0, ha1, ha2⟩ := flowWitness_aggLoad e
    rw [co2Cost_apply, Fin.sum_univ_three, ha0, ha1, ha2]
    dsimp [flowWitnessCo2]
    ring
  have hcost_opt :
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad flowWitnessOptSched) = 35 := by
    rw [hce]; simp [flowWitnessOptSched]; norm_num
  have hcost_sub :
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad flowWitnessSuboptSched) = 75 := by
    rw [hce]; simp [flowWitnessSuboptSched]; norm_num
  have hmin_tight : IsMinOn (fun e ↦ co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad e))
      flowWitnessInstance.tightSet flowWitnessOptSched := by
    intro e he
    have hj0 := he.sum_eq_energyReq 0
    have hj1 := he.sum_eq_energyReq 1
    rw [flowWitness_sum_zero] at hj0
    rw [flowWitness_sum_one] at hj1
    simp only [flowWitnessInstance, ChargingInstance.ofWindows_energyReq,
      flowWitnessJobs] at hj0 hj1
    have he10_le : e 1 0 ≤ 15 :=
      he.isFeasible.le_maxRate_of_avail (by simp [flowWitness_avail_iff])
    have he00_nn : 0 ≤ e 0 0 := he.isFeasible.nonneg 0 0
    have he21_nn : 0 ≤ e 2 1 := he.isFeasible.nonneg 2 1
    change co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad flowWitnessOptSched) ≤
      co2Cost flowWitnessCo2 (flowWitnessInstance.aggLoad e)
    rw [hcost_opt, hce]
    linarith
  have hreq : ∀ j, 0 ≤ flowWitnessInstance.energyReq j := by
    intro j; fin_cases j <;> simp [flowWitnessInstance, flowWitnessJobs]
  have hco2 : ∀ i, 0 ≤ flowWitnessCo2 i := by
    intro i; fin_cases i <;> simp [flowWitnessCo2]
  have hmin_feas :=
    (isMinOn_co2Cost_feasibleSet_iff_tightSet hreq hco2).2 hmin_tight
  have hmin_flow :=
    (isMinOn_co2Cost_tightSet_iff_isMinCost flowWitnessCo2 ht_opt).1 hmin_tight
  exact ⟨ht_opt, ht_sub, hcost_opt, hcost_sub, hmin_feas, hmin_flow⟩

end Witness

end Papers.arxiv_2504_06078
