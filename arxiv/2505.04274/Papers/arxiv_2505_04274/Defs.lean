module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip de Bruin, Marjan van den Akker,
   Kunal Kumar, Lisanne Heuseveldt, "Integrated Airline Fleet and Crew Recovery through Local
   Search", arXiv:2505.04274, https://arxiv.org/abs/2505.04274. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Data Types, Schedule Representation, and Cost Functionals (`arXiv:2505.04274`)

Core mathematical types, schedule variables, objective functionals (Section 3, Eq. (1)),
alternative delay/swap-penalty cost models (Section 5.3), and the KLM-style 8-flight,
2-aircraft, 3-crew reference instance from Figure 1 of Philip de Bruin, Marjan van den Akker,
Kunal Kumar, and Lisanne Heuseveldt, *Integrated Airline Fleet and Crew Recovery through Local
Search* (`main.tex`).

## Main declarations

- **Domain records and enumerations**: `FlightInfo`, `TailInfo`, `CrewInfo`, `MaintenanceInfo`,
  `PaxConnectionInfo`, `IssueKind`, `NeighbourOp`, `SearchStrategy`, `DisruptionKind`,
  `CostModelKind`.
- **Instance and recovery schedule**: `RecoveryInstance`, `RecoverySchedule`,
  `RecoverySchedule.effDep`, `RecoverySchedule.effArr`, `RecoverySchedule.tailInd`,
  `RecoverySchedule.crewInd`, `RecoverySchedule.cancelInd`, `RecoverySchedule.brokenInd`,
  `RecoverySchedule.crewSeq`, `taskOrig`, `taskDest`, `taskEffStart`, `taskEffEnd`.
- **Cost functionals (`\label{eq:objective}` & Section 5)**: `operationalAssignCost`,
  `delayPenaltyTotal`, `cancelPenaltyTotal`, `missedPaxTotal`, `nonPerformanceCost`, `totalCost`,
  `totalCost_eq_operational_add_npc`, `punctualityDelayCost`, `swapCount`, `swapPenalizedCost`.
- **Figure 1 / Figure 2 reference instance**: `klmFigure1Instance`, `klmFigure1Schedule`,
  `klmFigure1DelayedSchedule`.

## Source correspondence

- `3_problem_description.tex` (Section 3, Eq. `\label{eq:objective}`,
  Figure 1 `\label{fig:example_schedule}`).
- `4_local_search.tex` (Section 4, issue/neighbour/strategy types,
  Figure 2 `\label{fig:swap_neighbour_illustration}`).
- `5_results.tex` (Section 5, NPC vs. total cost, punctuality delay
  model, swap penalty).
-/

@[expose] public section

namespace Papers.arxiv_2505_04274

/-- Issue types guiding directed local search (`4_local_search.tex`, lines 22–25 and Table 1). -/
inductive IssueKind
  /-- Violation of tail minimum turnaround / non-overlap time. -/
  | overlapTail
  /-- Violation of crew minimum connection / non-overlap time. -/
  | overlapCrew
  /-- Simultaneous tail and crew overlap violation. -/
  | overlapTailAndCrew
  /-- Duty period exceeds the maximum allowed duration. -/
  | exceededDuty
  /-- Rest period falls short of the minimum required length. -/
  | notEnoughRest
  /-- Flight currently carries a positive delay. -/
  | delayedFlight
  /-- Flight is currently cancelled. -/
  | cancelledFlight
  /-- Planned passenger connection is broken. -/
  | missedPaxConnection
  deriving DecidableEq, Repr

/-- Local search neighbour operators (`4_local_search.tex`, Sections 4.1.1–4.1.2). -/
inductive NeighbourOp
  /-- Swap rotations between two tails of the same aircraft type. -/
  | swapTail
  /-- Swap flight sequences between two equally qualified cockpit crew members. -/
  | swapCrew
  /-- Swap flight sequences between two tail-crew pairs (allowing different aircraft types). -/
  | swapBoth
  /-- Move a rotation from one tail to another tail of the same aircraft type. -/
  | moveTail
  /-- Delay a flight and propagate necessary delays along its rotation. -/
  | delay
  /-- Remove an existing delay from a flight. -/
  | removeDelay
  /-- Cancel a full flight rotation. -/
  | cancel
  /-- Reinstate a previously cancelled flight rotation. -/
  | removeCancel
  deriving DecidableEq, Repr

/-- Neighbour generation strategies (`4_local_search.tex`, Section 4.2). -/
inductive SearchStrategy
  /-- Sample a single neighbour type and candidate uniformly/by preset weights. -/
  | randomNeighbour
  /-- Generate candidate sets and select the minimum-delta neighbour greedily. -/
  | candidatesBest
  /-- Generate candidate sets and sample according to SoftMin probabilities. -/
  | candidatesSoftMin
  deriving DecidableEq, Repr

/-- Disruption categories evaluated in Section 5 (`5_results.tex`, Section 5.1). -/
inductive DisruptionKind
  /-- Flight delay (FD) disruption scenario. -/
  | flightDelay
  /-- Unavailable flight resource (UR) disruption scenario. -/
  | unavailableResource
  deriving DecidableEq, Repr

/-- Delay cost model variants compared in Section 5.3 (`5_results.tex`, lines 299–305). -/
inductive CostModelKind
  /-- Realistic airline compensation and missed-connection cost model. -/
  | original
  /-- Punctuality-driven model penalizing delays (10× above 15 minutes) without connections. -/
  | punctuality
  deriving DecidableEq, Repr

/-- Scheduled flight leg $f \in F$ with departure/arrival times, origin/destination airports,
originally planned aircraft type, required cockpit crew complement, and underway status. -/
@[ext]
structure FlightInfo where
  /-- Scheduled departure time $f_d$. -/
  dep : ℝ
  /-- Scheduled arrival time $f_a$. -/
  arr : ℝ
  /-- Origin airport identifier. -/
  orig : ℕ
  /-- Destination airport identifier. -/
  dest : ℕ
  /-- Originally planned aircraft type. -/
  plannedType : ℕ
  /-- Required cockpit crew count. -/
  reqCrew : ℕ
  /-- Whether the flight is already underway and ineligible for reassignment/cancellation. -/
  underway : Bool

/-- Scheduled duration $f_a - f_d$ of flight `f`. -/
def FlightInfo.duration (f : FlightInfo) : ℝ :=
  f.arr - f.dep

lemma FlightInfo.duration_def (f : FlightInfo) : f.duration = f.arr - f.dep := rfl

@[simp, grind =]
lemma FlightInfo.duration_apply (f : FlightInfo) : f.duration = f.arr - f.dep := rfl

/-- Aircraft tail $r \in T$ with aircraft type, subtype, capacity, authorized airports, and
recovery-window boundary airports. -/
@[ext]
structure TailInfo where
  /-- Aircraft type identifier. -/
  tailType : ℕ
  /-- Aircraft subtype identifier governing turnaround times. -/
  subtype : ℕ
  /-- Passenger seating capacity. -/
  capacity : ℕ
  /-- Set of airports authorized for this tail. -/
  authorizedAirports : Finset ℕ
  /-- Tail airport at the start of the recovery window. -/
  initStartAirport : ℕ
  /-- Tail airport required at the end of the recovery window. -/
  initEndAirport : ℕ

/-- Cockpit crew member $c \in C$ with certified aircraft types, qualification class, and
recovery-window boundary airports. -/
@[ext]
structure CrewInfo where
  /-- Aircraft types this crew member is licensed to fly. -/
  certifiedTypes : Finset ℕ
  /-- Qualification class required to match for `SwapCrew`. -/
  qualifications : ℕ
  /-- Crew airport at the start of the recovery window. -/
  initStartAirport : ℕ
  /-- Crew airport required at the end of the recovery window. -/
  initEndAirport : ℕ

/-- Fixed maintenance task $m \in M$ (or resource-unavailability block $[s, e]$ from Section 4)
pinned to tail `tail` over `[startTime, endTime]` at airport `location`. -/
@[ext]
structure MaintenanceInfo (T : Type*) where
  /-- Tail on which the maintenance or unavailability block occurs. -/
  tail : T
  /-- Fixed start time $m_s$. -/
  startTime : ℝ
  /-- Fixed end time $m_e$. -/
  endTime : ℝ
  /-- Airport $m_l$ where the tail must be located at start and end. -/
  location : ℕ
  /-- Whether this fixed block models a disruption unavailability interval $[s, e]$. -/
  isUnavailBlock : Bool

/-- Planned passenger connection $p = (f, f') \in P$ with minimum connection time $t^{\text{pax}}_p$
and missed-connection cost $c^{\text{mc}}_p$. -/
@[ext]
structure PaxConnectionInfo (F : Type*) where
  /-- Incoming flight leg $f$. -/
  first : F
  /-- Connecting outbound flight leg $f'$. -/
  second : F
  /-- Minimum required passenger connection time $t^{\text{pax}}_p$. -/
  minConnTime : ℝ
  /-- Cost $c^{\text{mc}}_p$ of breaking connection $p$. -/
  missedCost : ℝ

/-- Complete problem data for an Integrated Airline Fleet and Crew Recovery instance over finite
sets of flights `F`, tails `T`, cockpit crew `C`, maintenance tasks `M`, and passenger connections
`P`. -/
@[ext]
structure RecoveryInstance (F T C M P : Type*) where
  /-- Flight specification map. -/
  flight : F → FlightInfo
  /-- Tail specification map. -/
  tail : T → TailInfo
  /-- Cockpit crew specification map. -/
  crew : C → CrewInfo
  /-- Fixed maintenance and unavailability task map. -/
  maint : M → MaintenanceInfo T
  /-- Planned passenger connection map. -/
  pax : P → PaxConnectionInfo F
  /-- Hub airport identifier $h$. -/
  hub : ℕ
  /-- Operational cost $c^{\text{op}}_{f, r}$ of flying `f` with tail `r`. -/
  opCost : F → T → ℝ
  /-- Passenger reassignment cost $c^{\text{reassign}}_{f, r}$. -/
  reassignCost : F → T → ℝ
  /-- Cancellation cost $c^{\text{cancel}}_f$. -/
  cancelCost : F → ℝ
  /-- Delay cost function $c^{\text{delay}}_f : \mathbb{R} \to \mathbb{R}$. -/
  delayCost : F → ℝ → ℝ
  /-- Maximum permissible delay $d_{\max}$. -/
  dMax : ℝ
  /-- Minimum aircraft turnaround time by subtype. -/
  tailTurnMin : ℕ → ℝ
  /-- Minimum crew connection time when staying on the same aircraft. -/
  crewSameTailMin : ℝ
  /-- Minimum crew connection time when switching aircraft. -/
  crewSwitchTailMin : ℝ
  /-- Maximum duty duration as a function of the number of flights in the duty. -/
  maxDutyDur : ℕ → ℝ
  /-- Minimum rest period as a function of the preceding duty's flight count. -/
  minRestDur : ℕ → ℝ
  /-- Initial planned tail assignment used to count assignment changes. -/
  initTailOf : F → Option T

/-- Recovery decision and route representation for a schedule: cancellation flags `y_f`, delays
`d_f`, tail and crew assignments `r_f`, `c_f`, broken passenger connections `z_p`, chronological
tail task chains `tailSeq`, and duty-partitioned crew flight sequences `crewDuties`. -/
@[ext]
structure RecoverySchedule (F T C M P : Type*) where
  /-- Flight cancellation flags $y_f$. -/
  cancelled : F → Bool
  /-- Flight delays $d_f$ in minutes. -/
  delay : F → ℝ
  /-- Assigned tail for each non-cancelled flight. -/
  tailOf : F → Option T
  /-- Assigned cockpit crew set for each non-cancelled flight. -/
  crewOf : F → Finset C
  /-- Broken passenger connection flags $z_p$. -/
  brokenConn : P → Bool
  /-- Chronological sequence of flights and maintenance tasks per tail. -/
  tailSeq : T → List (F ⊕ M)
  /-- Partition of each crew member's chronological flight sequence into duties. -/
  crewDuties : C → List (List F)

section ScheduleAPI

variable {F T C M P : Type*}

/-- Effective departure time $f_d + d_f$ of flight `f` under recovery schedule `sched`. -/
def RecoverySchedule.effDep (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) : ℝ :=
  (inst.flight f).dep + sched.delay f

lemma RecoverySchedule.effDep_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.effDep inst f = (inst.flight f).dep + sched.delay f := rfl

@[simp, grind =]
lemma RecoverySchedule.effDep_apply (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.effDep inst f = (inst.flight f).dep + sched.delay f := rfl

/-- Effective arrival time $f_a + d_f$ of flight `f` under recovery schedule `sched`. -/
def RecoverySchedule.effArr (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) : ℝ :=
  (inst.flight f).arr + sched.delay f

lemma RecoverySchedule.effArr_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.effArr inst f = (inst.flight f).arr + sched.delay f := rfl

@[simp, grind =]
lemma RecoverySchedule.effArr_apply (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.effArr inst f = (inst.flight f).arr + sched.delay f := rfl

/-- Delaying a flight preserves its flight duration (`3_problem_description.tex`, lines 45–47). -/
theorem RecoverySchedule.effArr_sub_effDep (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.effArr inst f - sched.effDep inst f = (inst.flight f).duration := by
  simp only [effArr_apply, effDep_apply, FlightInfo.duration_apply]
  ring

/-- Binary tail assignment indicator $r_f \in \{0, 1\}$. -/
noncomputable def RecoverySchedule.tailInd
    (sched : RecoverySchedule F T C M P) (r : T) (f : F) : ℝ :=
  @ite ℝ (sched.tailOf f = some r) (Classical.propDecidable _) 1 0

lemma RecoverySchedule.tailInd_def
    (sched : RecoverySchedule F T C M P) (r : T) (f : F) :
    sched.tailInd r f =
      @ite ℝ (sched.tailOf f = some r) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
lemma RecoverySchedule.tailInd_eq_one_iff
    (sched : RecoverySchedule F T C M P) (r : T) (f : F) :
    sched.tailInd r f = 1 ↔ sched.tailOf f = some r := by
  rw [tailInd_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma RecoverySchedule.tailInd_eq_zero_iff
    (sched : RecoverySchedule F T C M P) (r : T) (f : F) :
    sched.tailInd r f = 0 ↔ sched.tailOf f ≠ some r := by
  rw [tailInd_def]
  split_ifs with h <;> simp [h]

lemma RecoverySchedule.tailInd_of_eq
    {sched : RecoverySchedule F T C M P} {r : T} {f : F} (h : sched.tailOf f = some r) :
    sched.tailInd r f = 1 :=
  (sched.tailInd_eq_one_iff r f).mpr h

lemma RecoverySchedule.tailInd_of_ne
    {sched : RecoverySchedule F T C M P} {r : T} {f : F} (h : sched.tailOf f ≠ some r) :
    sched.tailInd r f = 0 :=
  (sched.tailInd_eq_zero_iff r f).mpr h

/-- Binary crew assignment indicator $c_f \in \{0, 1\}$. -/
noncomputable def RecoverySchedule.crewInd
    (sched : RecoverySchedule F T C M P) (c : C) (f : F) : ℝ :=
  @ite ℝ (c ∈ sched.crewOf f) (Classical.propDecidable _) 1 0

lemma RecoverySchedule.crewInd_def
    (sched : RecoverySchedule F T C M P) (c : C) (f : F) :
    sched.crewInd c f = @ite ℝ (c ∈ sched.crewOf f) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
lemma RecoverySchedule.crewInd_eq_one_iff
    (sched : RecoverySchedule F T C M P) (c : C) (f : F) :
    sched.crewInd c f = 1 ↔ c ∈ sched.crewOf f := by
  rw [crewInd_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma RecoverySchedule.crewInd_eq_zero_iff
    (sched : RecoverySchedule F T C M P) (c : C) (f : F) :
    sched.crewInd c f = 0 ↔ c ∉ sched.crewOf f := by
  rw [crewInd_def]
  split_ifs with h <;> simp [h]

lemma RecoverySchedule.crewInd_of_mem
    {sched : RecoverySchedule F T C M P} {c : C} {f : F} (h : c ∈ sched.crewOf f) :
    sched.crewInd c f = 1 :=
  (sched.crewInd_eq_one_iff c f).mpr h

lemma RecoverySchedule.crewInd_of_notMem
    {sched : RecoverySchedule F T C M P} {c : C} {f : F} (h : c ∉ sched.crewOf f) :
    sched.crewInd c f = 0 :=
  (sched.crewInd_eq_zero_iff c f).mpr h

/-- Binary flight cancellation indicator $y_f \in \{0, 1\}$. -/
def RecoverySchedule.cancelInd
    (sched : RecoverySchedule F T C M P) (f : F) : ℝ :=
  if sched.cancelled f then 1 else 0

lemma RecoverySchedule.cancelInd_def
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.cancelInd f = if sched.cancelled f then 1 else 0 := rfl

@[simp, grind =]
lemma RecoverySchedule.cancelInd_apply
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.cancelInd f = if sched.cancelled f then 1 else 0 := rfl

lemma RecoverySchedule.cancelInd_eq_one_iff
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.cancelInd f = 1 ↔ sched.cancelled f = true := by
  rw [cancelInd_apply]; split_ifs with h <;> simp [h]

lemma RecoverySchedule.cancelInd_eq_zero_iff
    (sched : RecoverySchedule F T C M P) (f : F) :
    sched.cancelInd f = 0 ↔ sched.cancelled f = false := by
  rw [cancelInd_apply]; split_ifs with h <;> simp [h]

/-- Binary broken passenger connection indicator $z_p \in \{0, 1\}$. -/
def RecoverySchedule.brokenInd
    (sched : RecoverySchedule F T C M P) (p : P) : ℝ :=
  if sched.brokenConn p then 1 else 0

lemma RecoverySchedule.brokenInd_def
    (sched : RecoverySchedule F T C M P) (p : P) :
    sched.brokenInd p = if sched.brokenConn p then 1 else 0 := rfl

@[simp, grind =]
lemma RecoverySchedule.brokenInd_apply
    (sched : RecoverySchedule F T C M P) (p : P) :
    sched.brokenInd p = if sched.brokenConn p then 1 else 0 := rfl

lemma RecoverySchedule.brokenInd_eq_one_iff
    (sched : RecoverySchedule F T C M P) (p : P) :
    sched.brokenInd p = 1 ↔ sched.brokenConn p = true := by
  rw [brokenInd_apply]; split_ifs with h <;> simp [h]

lemma RecoverySchedule.brokenInd_eq_zero_iff
    (sched : RecoverySchedule F T C M P) (p : P) :
    sched.brokenInd p = 0 ↔ sched.brokenConn p = false := by
  rw [brokenInd_apply]; split_ifs with h <;> simp [h]

/-- Flattened chronological flight sequence of crew member `c` from `sched.crewDuties c`. -/
def RecoverySchedule.crewSeq
    (sched : RecoverySchedule F T C M P) (c : C) : List F :=
  (sched.crewDuties c).flatten

lemma RecoverySchedule.crewSeq_def
    (sched : RecoverySchedule F T C M P) (c : C) :
    sched.crewSeq c = (sched.crewDuties c).flatten := rfl

@[simp, grind =]
lemma RecoverySchedule.crewSeq_apply
    (sched : RecoverySchedule F T C M P) (c : C) :
    sched.crewSeq c = (sched.crewDuties c).flatten := rfl

/-- Origin airport of a tail task item `F ⊕ M`. -/
def taskOrig (inst : RecoveryInstance F T C M P) : F ⊕ M → ℕ
  | Sum.inl f => (inst.flight f).orig
  | Sum.inr m => (inst.maint m).location

lemma taskOrig_def (inst : RecoveryInstance F T C M P) (x : F ⊕ M) :
    taskOrig inst x = match x with
      | Sum.inl f => (inst.flight f).orig
      | Sum.inr m => (inst.maint m).location := rfl

@[simp, grind =]
lemma taskOrig_inl (inst : RecoveryInstance F T C M P) (f : F) :
    taskOrig inst (Sum.inl f) = (inst.flight f).orig := rfl

@[simp, grind =]
lemma taskOrig_inr (inst : RecoveryInstance F T C M P) (m : M) :
    taskOrig inst (Sum.inr m) = (inst.maint m).location := rfl

/-- Destination airport of a tail task item `F ⊕ M`. -/
def taskDest (inst : RecoveryInstance F T C M P) : F ⊕ M → ℕ
  | Sum.inl f => (inst.flight f).dest
  | Sum.inr m => (inst.maint m).location

lemma taskDest_def (inst : RecoveryInstance F T C M P) (x : F ⊕ M) :
    taskDest inst x = match x with
      | Sum.inl f => (inst.flight f).dest
      | Sum.inr m => (inst.maint m).location := rfl

@[simp, grind =]
lemma taskDest_inl (inst : RecoveryInstance F T C M P) (f : F) :
    taskDest inst (Sum.inl f) = (inst.flight f).dest := rfl

@[simp, grind =]
lemma taskDest_inr (inst : RecoveryInstance F T C M P) (m : M) :
    taskDest inst (Sum.inr m) = (inst.maint m).location := rfl

/-- Effective start time of a tail task item `F ⊕ M`. -/
def taskEffStart (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : F ⊕ M → ℝ
  | Sum.inl f => sched.effDep inst f
  | Sum.inr m => (inst.maint m).startTime

lemma taskEffStart_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (x : F ⊕ M) :
    taskEffStart inst sched x = match x with
      | Sum.inl f => sched.effDep inst f
      | Sum.inr m => (inst.maint m).startTime := rfl

@[simp, grind =]
lemma taskEffStart_inl (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    taskEffStart inst sched (Sum.inl f) = sched.effDep inst f := rfl

@[simp, grind =]
lemma taskEffStart_inr (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (m : M) :
    taskEffStart inst sched (Sum.inr m) = (inst.maint m).startTime := rfl

/-- Effective end time of a tail task item `F ⊕ M`. -/
def taskEffEnd (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : F ⊕ M → ℝ
  | Sum.inl f => sched.effArr inst f
  | Sum.inr m => (inst.maint m).endTime

lemma taskEffEnd_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (x : F ⊕ M) :
    taskEffEnd inst sched x = match x with
      | Sum.inl f => sched.effArr inst f
      | Sum.inr m => (inst.maint m).endTime := rfl

@[simp, grind =]
lemma taskEffEnd_inl (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f : F) :
    taskEffEnd inst sched (Sum.inl f) = sched.effArr inst f := rfl

@[simp, grind =]
lemma taskEffEnd_inr (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (m : M) :
    taskEffEnd inst sched (Sum.inr m) = (inst.maint m).endTime := rfl

end ScheduleAPI

/-! ### Objective Functionals and Cost Models -/

section CostFunctionals

variable {F T C M P : Type*}

/-- Operational plus tail-reassignment cost term
$\sum_{f \in F} \sum_{r \in T} r_f (c^{\text{op}}_{f, r} + c^{\text{reassign}}_{f, r})$
from Eq. `\label{eq:objective}` (`3_problem_description.tex`, line 73). -/
noncomputable def operationalAssignCost [Fintype F] [Fintype T]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ f : F, ∑ r : T, sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r)

lemma operationalAssignCost_def [Fintype F] [Fintype T]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    operationalAssignCost inst sched =
      ∑ f : F, ∑ r : T, sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r) := rfl

/-- Flight cancellation cost term $\sum_{f \in F} y_f c^{\text{cancel}}_f$ from Eq.
`\label{eq:objective}` (`3_problem_description.tex`, line 74). -/
def cancelPenaltyTotal [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ f : F, sched.cancelInd f * inst.cancelCost f

lemma cancelPenaltyTotal_def [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    cancelPenaltyTotal inst sched = ∑ f : F, sched.cancelInd f * inst.cancelCost f := rfl

/-- Flight delay cost term $\sum_{f \in F} c^{\text{delay}}_f(d_f)$ from Eq.
`\label{eq:objective}` (`3_problem_description.tex`, line 75). -/
def delayPenaltyTotal [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ f : F, inst.delayCost f (sched.delay f)

lemma delayPenaltyTotal_def [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    delayPenaltyTotal inst sched = ∑ f : F, inst.delayCost f (sched.delay f) := rfl

/-- Missed passenger connection cost term $\sum_{p \in P} z_p c^{\text{mc}}_p$ from Eq.
`\label{eq:objective}` (`3_problem_description.tex`, line 76). -/
def missedPaxTotal [Fintype P] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ p : P, sched.brokenInd p * (inst.pax p).missedCost

lemma missedPaxTotal_def [Fintype P] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    missedPaxTotal inst sched = ∑ p : P, sched.brokenInd p * (inst.pax p).missedCost := rfl

/-- Non-Performance Cost (NPC): sum of cancellation, delay, and missed passenger connection costs
(`5_results.tex`, lines 153–154). -/
def nonPerformanceCost [Fintype F] [Fintype P] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  cancelPenaltyTotal inst sched + delayPenaltyTotal inst sched + missedPaxTotal inst sched

lemma nonPerformanceCost_def [Fintype F] [Fintype P] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    nonPerformanceCost inst sched =
      cancelPenaltyTotal inst sched + delayPenaltyTotal inst sched +
        missedPaxTotal inst sched := rfl

/-- Total schedule recovery cost objective from Eq. `\label{eq:objective}`
(`3_problem_description.tex`, lines 72–77). -/
noncomputable def totalCost [Fintype F] [Fintype T] [Fintype P]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) : ℝ :=
  operationalAssignCost inst sched + cancelPenaltyTotal inst sched +
    delayPenaltyTotal inst sched + missedPaxTotal inst sched

lemma totalCost_def [Fintype F] [Fintype T] [Fintype P]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    totalCost inst sched =
      operationalAssignCost inst sched + cancelPenaltyTotal inst sched +
        delayPenaltyTotal inst sched + missedPaxTotal inst sched := rfl

/-- Exact decomposition of `totalCost` into operational assignment cost plus Non-Performance Cost
(`5_results.tex`, lines 153–154). -/
theorem totalCost_eq_operational_add_npc [Fintype F] [Fintype T] [Fintype P]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    totalCost inst sched = operationalAssignCost inst sched + nonPerformanceCost inst sched := by
  rw [totalCost_def, nonPerformanceCost_def]
  ring

/-- Same-type assignments have zero reassignment cost (`3_problem_description.tex`, line 58),
leaving only `opCost` in the tail assignment term for flight `f`. -/
theorem operationalAssignCost_term_of_same_type (inst : RecoveryInstance F T C M P)
    (hZero : ∀ f r, (inst.tail r).tailType = (inst.flight f).plannedType →
      inst.reassignCost f r = 0)
    (sched : RecoverySchedule F T C M P) (f : F) (r : T) (hAssign : sched.tailOf f = some r)
    (hSame : (inst.tail r).tailType = (inst.flight f).plannedType) :
    sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r) = inst.opCost f r := by
  rw [RecoverySchedule.tailInd_of_eq hAssign, one_mul, hZero f r hSame, add_zero]

/-- Punctuality delay cost model (`5_results.tex`, lines 301–303): penalizes positive delays and
multiplies the penalty by `10` when delay strictly exceeds `15` minutes. -/
noncomputable def punctualityDelayCost (basePenalty : F → ℝ) (f : F) (d : ℝ) : ℝ := by
  classical
  exact if d ≤ 0 then 0 else if d ≤ 15 then basePenalty f else 10 * basePenalty f

lemma punctualityDelayCost_def (basePenalty : F → ℝ) (f : F) (d : ℝ) :
    punctualityDelayCost basePenalty f d =
      (by classical exact if d ≤ 0 then 0 else if d ≤ 15 then basePenalty f else
        10 * basePenalty f) := rfl

/-- When `0 ≤ basePenalty f`, the punctuality delay cost function is monotone nondecreasing in
delay `d`. -/
theorem punctualityDelayCost_monotone {basePenalty : F → ℝ}
    (hbase : ∀ f, 0 ≤ basePenalty f) (f : F) :
    Monotone (punctualityDelayCost basePenalty f) := by
  classical
  intro d₁ d₂ hd
  rw [punctualityDelayCost_def, punctualityDelayCost_def]
  have h0 : 0 ≤ basePenalty f := hbase f
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact h0
  · linarith
  · exfalso; linarith
  · exact le_rfl
  · linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact le_rfl

/-- Number of flights whose tail assignment changed from the initial schedule `inst.initTailOf`
(`5_results.tex`, lines 365–373). -/
noncomputable def swapCount [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : F ↦ sched.tailOf f ≠ inst.initTailOf f).card

lemma swapCount_def [Fintype F] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    swapCount inst sched =
      (by classical exact (Finset.univ.filter fun f : F ↦
        sched.tailOf f ≠ inst.initTailOf f).card) := rfl

/-- Objective augmented with a linear swap penalty `gamma * swapCount`
(`5_results.tex`, lines 365–373). -/
noncomputable def swapPenalizedCost [Fintype F] [Fintype T] [Fintype P]
    (inst : RecoveryInstance F T C M P) (gamma : ℝ) (sched : RecoverySchedule F T C M P) : ℝ :=
  totalCost inst sched + gamma * (swapCount inst sched : ℝ)

lemma swapPenalizedCost_def [Fintype F] [Fintype T] [Fintype P]
    (inst : RecoveryInstance F T C M P) (gamma : ℝ) (sched : RecoverySchedule F T C M P) :
    swapPenalizedCost inst gamma sched =
      totalCost inst sched + gamma * (swapCount inst sched : ℝ) := rfl

end CostFunctionals

/-! ### KLM Figure 1 Reference Instance (8 Flights, 2 Aircraft, 3 Cockpit Crew) -/

section KlmFigure1

/-- Flight definitions matching Figure 1 (`figure_schedule_example.tex`):
`0: KL982`, `1: KL923`, `2: KL924`, `3: KL1453`, `4: KL1454`, `5: KL1604`, `6: KL1531`,
`7: KL1532` around hub `0` and outstations `1..5`. -/
def klmFigure1Flight : Fin 8 → FlightInfo
  | 0 => ⟨65, 235, 1, 0, 0, 1, false⟩
  | 1 => ⟨265, 425, 0, 2, 0, 1, false⟩
  | 2 => ⟨455, 575, 2, 0, 0, 1, false⟩
  | 3 => ⟨620, 740, 0, 3, 0, 1, false⟩
  | 4 => ⟨780, 900, 3, 0, 0, 1, false⟩
  | 5 => ⟨100, 220, 4, 0, 0, 1, false⟩
  | 6 => ⟨340, 460, 0, 5, 0, 1, false⟩
  | 7 => ⟨500, 620, 5, 0, 0, 1, false⟩

@[simp] lemma klmFigure1Flight_zero : klmFigure1Flight 0 = ⟨65, 235, 1, 0, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_one : klmFigure1Flight 1 = ⟨265, 425, 0, 2, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_two : klmFigure1Flight 2 = ⟨455, 575, 2, 0, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_three : klmFigure1Flight 3 = ⟨620, 740, 0, 3, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_four : klmFigure1Flight 4 = ⟨780, 900, 3, 0, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_five : klmFigure1Flight 5 = ⟨100, 220, 4, 0, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_six : klmFigure1Flight 6 = ⟨340, 460, 0, 5, 0, 1, false⟩ := rfl
@[simp] lemma klmFigure1Flight_seven : klmFigure1Flight 7 = ⟨500, 620, 5, 0, 0, 1, false⟩ := rfl

/-- Tail definitions for `PHABC` (`0`) and `PHRNG` (`1`) from Figure 1. -/
def klmFigure1Tail : Fin 2 → TailInfo
  | 0 => ⟨0, 0, 180, {0, 1, 2, 3, 4, 5}, 1, 0⟩
  | 1 => ⟨0, 0, 180, {0, 1, 2, 3, 4, 5}, 4, 0⟩

@[simp] lemma klmFigure1Tail_zero :
    klmFigure1Tail 0 = ⟨0, 0, 180, {0, 1, 2, 3, 4, 5}, 1, 0⟩ := rfl
@[simp] lemma klmFigure1Tail_one :
    klmFigure1Tail 1 = ⟨0, 0, 180, {0, 1, 2, 3, 4, 5}, 4, 0⟩ := rfl

/-- Cockpit crew definitions (`0`: purple, `1`: red, `2`: blue) from Figure 1. -/
def klmFigure1Crew : Fin 3 → CrewInfo
  | 0 => ⟨{0}, 0, 1, 0⟩
  | 1 => ⟨{0}, 0, 0, 0⟩
  | 2 => ⟨{0}, 0, 4, 0⟩

@[simp] lemma klmFigure1Crew_zero : klmFigure1Crew 0 = ⟨{0}, 0, 1, 0⟩ := rfl
@[simp] lemma klmFigure1Crew_one : klmFigure1Crew 1 = ⟨{0}, 0, 0, 0⟩ := rfl
@[simp] lemma klmFigure1Crew_two : klmFigure1Crew 2 = ⟨{0}, 0, 4, 0⟩ := rfl

/-- Initial tail assignment of the 8 flights in Figure 1. -/
def klmFigure1InitTailOf : Fin 8 → Option (Fin 2)
  | 0 => some 0
  | 1 => some 0
  | 2 => some 0
  | 3 => some 0
  | 4 => some 0
  | 5 => some 1
  | 6 => some 1
  | 7 => some 1

@[simp] lemma klmFigure1InitTailOf_zero : klmFigure1InitTailOf 0 = some 0 := rfl
@[simp] lemma klmFigure1InitTailOf_one : klmFigure1InitTailOf 1 = some 0 := rfl
@[simp] lemma klmFigure1InitTailOf_two : klmFigure1InitTailOf 2 = some 0 := rfl
@[simp] lemma klmFigure1InitTailOf_three : klmFigure1InitTailOf 3 = some 0 := rfl
@[simp] lemma klmFigure1InitTailOf_four : klmFigure1InitTailOf 4 = some 0 := rfl
@[simp] lemma klmFigure1InitTailOf_five : klmFigure1InitTailOf 5 = some 1 := rfl
@[simp] lemma klmFigure1InitTailOf_six : klmFigure1InitTailOf 6 = some 1 := rfl
@[simp] lemma klmFigure1InitTailOf_seven : klmFigure1InitTailOf 7 = some 1 := rfl

/-- Initial crew assignment of the 8 flights in Figure 1. -/
def klmFigure1InitCrewOf : Fin 8 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {1}
  | 3 => {1}
  | 4 => {1}
  | 5 => {2}
  | 6 => {0}
  | 7 => {0}

@[simp] lemma klmFigure1InitCrewOf_zero : klmFigure1InitCrewOf 0 = {0} := rfl
@[simp] lemma klmFigure1InitCrewOf_one : klmFigure1InitCrewOf 1 = {1} := rfl
@[simp] lemma klmFigure1InitCrewOf_two : klmFigure1InitCrewOf 2 = {1} := rfl
@[simp] lemma klmFigure1InitCrewOf_three : klmFigure1InitCrewOf 3 = {1} := rfl
@[simp] lemma klmFigure1InitCrewOf_four : klmFigure1InitCrewOf 4 = {1} := rfl
@[simp] lemma klmFigure1InitCrewOf_five : klmFigure1InitCrewOf 5 = {2} := rfl
@[simp] lemma klmFigure1InitCrewOf_six : klmFigure1InitCrewOf 6 = {0} := rfl
@[simp] lemma klmFigure1InitCrewOf_seven : klmFigure1InitCrewOf 7 = {0} := rfl

/-- Complete KLM Figure 1 problem instance (`Fin 8` flights, `Fin 2` aircraft, `Fin 3` crew,
empty maintenance `Fin 0`, `Fin 1` passenger connection `KL982 → KL1531`). -/
noncomputable def klmFigure1Instance :
    RecoveryInstance (Fin 8) (Fin 2) (Fin 3) (Fin 0) (Fin 1) where
  flight := klmFigure1Flight
  tail := klmFigure1Tail
  crew := klmFigure1Crew
  maint := fun m ↦ m.elim0
  pax := fun _ ↦ ⟨0, 6, 45, 500⟩
  hub := 0
  opCost := fun _ _ ↦ 1000
  reassignCost := fun _ _ ↦ 0
  cancelCost := fun _ ↦ 5000
  delayCost := fun _ d ↦ by
    classical exact if d ≤ 0 then 0 else if d ≤ 30 then 200 else 600
  dMax := 180
  tailTurnMin := fun _ ↦ 30
  crewSameTailMin := 30
  crewSwitchTailMin := 45
  maxDutyDur := fun _ ↦ 720
  minRestDur := fun _ ↦ 600
  initTailOf := klmFigure1InitTailOf

@[simp] lemma klmFigure1Instance_flight : klmFigure1Instance.flight = klmFigure1Flight := rfl
@[simp] lemma klmFigure1Instance_tail : klmFigure1Instance.tail = klmFigure1Tail := rfl
@[simp] lemma klmFigure1Instance_crew : klmFigure1Instance.crew = klmFigure1Crew := rfl
@[simp] lemma klmFigure1Instance_hub : klmFigure1Instance.hub = 0 := rfl
@[simp] lemma klmFigure1Instance_opCost (f : Fin 8) (r : Fin 2) :
    klmFigure1Instance.opCost f r = 1000 := rfl
@[simp] lemma klmFigure1Instance_reassignCost (f : Fin 8) (r : Fin 2) :
    klmFigure1Instance.reassignCost f r = 0 := rfl
@[simp] lemma klmFigure1Instance_cancelCost (f : Fin 8) :
    klmFigure1Instance.cancelCost f = 5000 := rfl
@[simp] lemma klmFigure1Instance_delayCost (f : Fin 8) (d : ℝ) :
    klmFigure1Instance.delayCost f d =
      (by classical exact if d ≤ 0 then 0 else if d ≤ 30 then 200 else 600) := rfl
@[simp] lemma klmFigure1Instance_dMax : klmFigure1Instance.dMax = 180 := rfl
@[simp] lemma klmFigure1Instance_tailTurnMin (s : ℕ) :
    klmFigure1Instance.tailTurnMin s = 30 := rfl
@[simp] lemma klmFigure1Instance_crewSameTailMin : klmFigure1Instance.crewSameTailMin = 30 := rfl
@[simp] lemma klmFigure1Instance_crewSwitchTailMin :
    klmFigure1Instance.crewSwitchTailMin = 45 := rfl
@[simp] lemma klmFigure1Instance_maxDutyDur (k : ℕ) : klmFigure1Instance.maxDutyDur k = 720 := rfl
@[simp] lemma klmFigure1Instance_minRestDur (k : ℕ) : klmFigure1Instance.minRestDur k = 600 := rfl
@[simp] lemma klmFigure1Instance_pax (p : Fin 1) :
    klmFigure1Instance.pax p = ⟨0, 6, 45, 500⟩ := rfl
@[simp] lemma klmFigure1Instance_initTailOf :
    klmFigure1Instance.initTailOf = klmFigure1InitTailOf := rfl

/-- Undisrupted initial schedule from Figure 1 (`figure_schedule_example.tex`). -/
def klmFigure1Schedule : RecoverySchedule (Fin 8) (Fin 2) (Fin 3) (Fin 0) (Fin 1) where
  cancelled := fun _ ↦ false
  delay := fun _ ↦ 0
  tailOf := klmFigure1InitTailOf
  crewOf := klmFigure1InitCrewOf
  brokenConn := fun _ ↦ false
  tailSeq := fun r ↦ match r with
    | 0 => [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4]
    | 1 => [Sum.inl 5, Sum.inl 6, Sum.inl 7]
  crewDuties := fun c ↦ match c with
    | 0 => [[0, 6, 7]]
    | 1 => [[1, 2, 3, 4]]
    | 2 => [[5]]

@[simp] lemma klmFigure1Schedule_cancelled (f : Fin 8) :
    klmFigure1Schedule.cancelled f = false := rfl
@[simp] lemma klmFigure1Schedule_delay (f : Fin 8) :
    klmFigure1Schedule.delay f = 0 := rfl
@[simp] lemma klmFigure1Schedule_tailOf :
    klmFigure1Schedule.tailOf = klmFigure1InitTailOf := rfl
@[simp] lemma klmFigure1Schedule_crewOf :
    klmFigure1Schedule.crewOf = klmFigure1InitCrewOf := rfl
@[simp] lemma klmFigure1Schedule_brokenConn (p : Fin 1) :
    klmFigure1Schedule.brokenConn p = false := rfl
@[simp] lemma klmFigure1Schedule_tailSeq_zero :
    klmFigure1Schedule.tailSeq 0 =
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4] := rfl
@[simp] lemma klmFigure1Schedule_tailSeq_one :
    klmFigure1Schedule.tailSeq 1 = [Sum.inl 5, Sum.inl 6, Sum.inl 7] := rfl
@[simp] lemma klmFigure1Schedule_crewDuties_zero :
    klmFigure1Schedule.crewDuties 0 = [[0, 6, 7]] := rfl
@[simp] lemma klmFigure1Schedule_crewDuties_one :
    klmFigure1Schedule.crewDuties 1 = [[1, 2, 3, 4]] := rfl
@[simp] lemma klmFigure1Schedule_crewDuties_two :
    klmFigure1Schedule.crewDuties 2 = [[5]] := rfl

/-- Disrupted Figure 1 schedule from Figure 2 (`figure_swap_neighbour.tex`), where `KL982` (`0`)
incurs a `45`-minute arrival delay causing an overlap with `KL923` (`1`). -/
def klmFigure1DelayedSchedule : RecoverySchedule (Fin 8) (Fin 2) (Fin 3) (Fin 0) (Fin 1) where
  cancelled := fun _ ↦ false
  delay := fun f ↦ if f = 0 then 45 else 0
  tailOf := klmFigure1InitTailOf
  crewOf := klmFigure1InitCrewOf
  brokenConn := fun _ ↦ false
  tailSeq := klmFigure1Schedule.tailSeq
  crewDuties := klmFigure1Schedule.crewDuties

@[simp] lemma klmFigure1DelayedSchedule_cancelled (f : Fin 8) :
    klmFigure1DelayedSchedule.cancelled f = false := rfl
@[simp] lemma klmFigure1DelayedSchedule_delay (f : Fin 8) :
    klmFigure1DelayedSchedule.delay f = if f = 0 then 45 else 0 := rfl
@[simp] lemma klmFigure1DelayedSchedule_tailOf :
    klmFigure1DelayedSchedule.tailOf = klmFigure1InitTailOf := rfl
@[simp] lemma klmFigure1DelayedSchedule_crewOf :
    klmFigure1DelayedSchedule.crewOf = klmFigure1InitCrewOf := rfl
@[simp] lemma klmFigure1DelayedSchedule_brokenConn (p : Fin 1) :
    klmFigure1DelayedSchedule.brokenConn p = false := rfl
@[simp] lemma klmFigure1DelayedSchedule_tailSeq :
    klmFigure1DelayedSchedule.tailSeq = klmFigure1Schedule.tailSeq := rfl
@[simp] lemma klmFigure1DelayedSchedule_crewDuties :
    klmFigure1DelayedSchedule.crewDuties = klmFigure1Schedule.crewDuties := rfl

/-- Verification that the undisturbed Figure 1 schedule has total cost `8000` (all `8` flights at
`opCost = 1000`, `0` NPC) and `0` swaps. -/
theorem klmFigure1Schedule_totalCost :
    totalCost klmFigure1Instance klmFigure1Schedule = 8000 ∧
      nonPerformanceCost klmFigure1Instance klmFigure1Schedule = 0 := by
  have hop : operationalAssignCost klmFigure1Instance klmFigure1Schedule = 8000 := by
    rw [operationalAssignCost_def]
    simp only [Fin.sum_univ_eight, Fin.sum_univ_two]
    have h00 : klmFigure1Schedule.tailInd 0 0 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h01 : klmFigure1Schedule.tailInd 1 0 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h10 : klmFigure1Schedule.tailInd 0 1 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h11 : klmFigure1Schedule.tailInd 1 1 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h20 : klmFigure1Schedule.tailInd 0 2 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h21 : klmFigure1Schedule.tailInd 1 2 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h30 : klmFigure1Schedule.tailInd 0 3 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h31 : klmFigure1Schedule.tailInd 1 3 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h40 : klmFigure1Schedule.tailInd 0 4 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h41 : klmFigure1Schedule.tailInd 1 4 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h50 : klmFigure1Schedule.tailInd 0 5 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h51 : klmFigure1Schedule.tailInd 1 5 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h60 : klmFigure1Schedule.tailInd 0 6 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h61 : klmFigure1Schedule.tailInd 1 6 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    have h70 : klmFigure1Schedule.tailInd 0 7 = 0 :=
      RecoverySchedule.tailInd_of_ne (by decide)
    have h71 : klmFigure1Schedule.tailInd 1 7 = 1 :=
      RecoverySchedule.tailInd_of_eq (by decide)
    simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51, h60, h61, h70, h71]
    simp only [klmFigure1Instance]
    norm_num
  have hcan : cancelPenaltyTotal klmFigure1Instance klmFigure1Schedule = 0 := by
    rw [cancelPenaltyTotal_def]
    simp [klmFigure1Schedule]
  have hdel : delayPenaltyTotal klmFigure1Instance klmFigure1Schedule = 0 := by
    rw [delayPenaltyTotal_def]
    classical
    simp [klmFigure1Schedule, klmFigure1Instance]
  have hmis : missedPaxTotal klmFigure1Instance klmFigure1Schedule = 0 := by
    rw [missedPaxTotal_def]
    simp [klmFigure1Schedule]
  rw [totalCost_eq_operational_add_npc, nonPerformanceCost_def, hop, hcan, hdel, hmis]
  norm_num

end KlmFigure1

end Papers.arxiv_2505_04274
