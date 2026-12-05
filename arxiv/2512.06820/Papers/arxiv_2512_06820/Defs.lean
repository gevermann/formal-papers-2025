module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Novak, Andrzej Gnatowski, Premysl
   Sucha, "Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient
   Turnaround Time", arXiv:2512.06820 (v2), https://arxiv.org/abs/2512.06820, DOI:
   https://doi.org/10.1007/s10729-026-09756-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

/-!
# Core Domain Types and Constants for Clinical Centrifuge Batching

Shared data structures, physical constants, sample timing quantities, discrete-event simulation
states, piecewise-linear transport CDF knots, and optimization variable bundles for
*Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient Turnaround Time*
(`arXiv:2512.06820v2`).

## Main declarations

- `Priority`: three-tier clinical urgency order (`routine < statim < vital`) with `LinearOrder`
  instance and rank API.
- `LabSample`: individual patient specimen record (`regTime`, `transportTime`, `procTime`,
  `priority`, `ward`), timing formulas (`arrival`, `completion`, `patientTAT`, `labTAT`,
  `waitTime`), nonnegativity predicate `IsSampleTimingRegular`, and parallel method approximation
  `longestMethodProcTime`.
- `CentrifugeSpec`, `dxA5000Spec`, `secondsPerMinute`, `secondsPerDay`, `vitalTimeoutSec`,
  `statimRoutineTimeoutSec`: DxA 5000 hardware and policy constants (`N = 56`, `δ = 900` s, 24 h
  horizon, 2 min / 4 min timeouts).
- `DESEventKind`, `DESEvent`, `DESState`, `DispatchAction`: discrete-event simulation state and
  control actions.
- `PiecewiseLinearCdf`, `IsPiecewiseLinearCdf`: piecewise-linear cumulative distribution function
  knot representation and admissibility predicate.
- `StochasticMIQPVars`, `OfflineMILPVars`: optimization variable structures for the stochastic
  two-batch MIQP and offline hierarchical MILP formulations.

## Source correspondence

- Section 3, Table 1, Sections 4.1–4.2, Section 4.4 (Equations `(4.1)–(4.24)`), and Appendix A
  (Equations `(A.1)–(A.8)`) in `main_arxiv.tex`.

## Formalization notes

None in core type definitions; model and algorithm statement discrepancies in `main_arxiv.tex` are
analyzed in the corresponding modules (`StochasticMIQP`, `OfflineMILP`, `MaxTATAlgorithm`,
`MaxTATErrata`).
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

/-! ### Clinical priority levels -/

section Priority

/-- Clinical priority of a laboratory sample ordered as `routine < statim < vital`. -/
inductive Priority : Type
  | routine
  | statim
  | vital
  deriving DecidableEq, Repr

/-- Integer urgency rank (`routine ↦ 0`, `statim ↦ 1`, `vital ↦ 2`). -/
def Priority.rank : Priority → ℕ
  | .routine => 0
  | .statim => 1
  | .vital => 2

@[simp] lemma Priority.rank_routine : Priority.routine.rank = 0 := rfl
@[simp] lemma Priority.rank_statim : Priority.statim.rank = 1 := rfl
@[simp] lemma Priority.rank_vital : Priority.vital.rank = 2 := rfl

lemma Priority.rank_injective : Function.Injective Priority.rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [Priority.rank]

/-- Linear urgency order `routine < statim < vital`. -/
instance : LinearOrder Priority where
  le a b := a.rank ≤ b.rank
  lt a b := a.rank < b.rank
  le_refl a := le_rfl
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm _ _ h1 h2 := Priority.rank_injective (Nat.le_antisymm h1 h2)
  le_total a b := Nat.le_total a.rank b.rank
  toDecidableLE a b := inferInstanceAs (Decidable (a.rank ≤ b.rank))
  toDecidableLT a b := inferInstanceAs (Decidable (a.rank < b.rank))
  toDecidableEq := inferInstance

@[simp] lemma Priority.le_iff_rank_le (a b : Priority) : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl
@[simp] lemma Priority.lt_iff_rank_lt (a b : Priority) : a < b ↔ a.rank < b.rank := Iff.rfl

lemma Priority.routine_lt_statim : Priority.routine < Priority.statim := by decide
lemma Priority.statim_lt_vital : Priority.statim < Priority.vital := by decide
lemma Priority.routine_lt_vital : Priority.routine < Priority.vital := by decide

end Priority

/-! ### Physical constants and centrifuge specifications -/

section Constants

/-- Seconds per minute (`60`). -/
def secondsPerMinute : ℝ := 60

lemma secondsPerMinute_def : secondsPerMinute = 60 := rfl

/-- Seconds in a 24-hour scheduling horizon (`86400 = 24 * 60 * 60`). -/
def secondsPerDay : ℝ := 86400

lemma secondsPerDay_def : secondsPerDay = 86400 := rfl

/-- Natural-number 24-hour scheduling horizon in seconds (`86400`). -/
def secondsPerDayNat : ℕ := 86400

lemma secondsPerDayNat_def : secondsPerDayNat = 86400 := rfl

/-- Short idle timeout for `vital` samples in seconds (`120` s = 2 min). -/
def vitalTimeoutSec : ℝ := 120

lemma vitalTimeoutSec_def : vitalTimeoutSec = 120 := rfl

/-- Idle timeout for `statim` and `routine` samples in seconds (`240` s = 4 min). -/
def statimRoutineTimeoutSec : ℝ := 240

lemma statimRoutineTimeoutSec_def : statimRoutineTimeoutSec = 240 := rfl

/-- Centrifuge specification consisting of batch capacity `capacity` and uniform cycle duration
`cycleTime` (loading, spinning, and unloading). -/
@[ext]
structure CentrifugeSpec where
  /-- Maximum number of samples per batch (`N`). -/
  capacity : ℕ
  /-- Uniform centrifuge cycle duration in seconds (`δ`). -/
  cycleTime : ℝ

/-- Non-degeneracy condition for a centrifuge specification: positive batch capacity and strictly
positive cycle time. -/
def IsCentrifugeSpecRegular (spec : CentrifugeSpec) : Prop :=
  0 < spec.capacity ∧ 0 < spec.cycleTime

lemma isCentrifugeSpecRegular_def (spec : CentrifugeSpec) :
    IsCentrifugeSpecRegular spec = (0 < spec.capacity ∧ 0 < spec.cycleTime) := rfl

@[simp, grind =]
lemma isCentrifugeSpecRegular_iff (spec : CentrifugeSpec) :
    IsCentrifugeSpecRegular spec ↔ 0 < spec.capacity ∧ 0 < spec.cycleTime := Iff.rfl

/-- Beckman Coulter DxA 5000 centrifuge parameters from Section 3 (`N = 56`, `δ = 15 * 60 = 900` s).
-/
def dxA5000Spec : CentrifugeSpec where
  capacity := 56
  cycleTime := 900

@[simp] lemma dxA5000Spec_capacity : dxA5000Spec.capacity = 56 := rfl
@[simp] lemma dxA5000Spec_cycleTime : dxA5000Spec.cycleTime = 900 := rfl

/-- `dxA5000Spec` satisfies `IsCentrifugeSpecRegular`. -/
theorem isCentrifugeSpecRegular_dxA5000Spec : IsCentrifugeSpecRegular dxA5000Spec := by
  rw [isCentrifugeSpecRegular_iff, dxA5000Spec_capacity, dxA5000Spec_cycleTime]
  exact ⟨by decide, by norm_num⟩

end Constants

/-! ### Clinical laboratory samples and timing formulas -/

section LabSample

/-- Realized clinical laboratory sample record in seconds. -/
@[ext]
structure LabSample where
  /-- Sample registration and draw time (`\hat{r}_j`). -/
  regTime : ℝ
  /-- Sample transportation time from ward to laboratory (`\hat{\tau}_j`). -/
  transportTime : ℝ
  /-- Deterministic post-centrifugation analytical processing time (`p_j`). -/
  procTime : ℝ
  /-- Clinical priority tier (`λ_j`). -/
  priority : Priority
  /-- Originating hospital ward index (`w_j`). -/
  ward : ℕ

/-- Laboratory arrival time `s.regTime + s.transportTime` (`\hat{a}_j = \hat{r}_j + \hat{\tau}_j`).
-/
def LabSample.arrival (s : LabSample) : ℝ :=
  s.regTime + s.transportTime

lemma LabSample.arrival_def (s : LabSample) :
    s.arrival = s.regTime + s.transportTime := rfl

@[simp, grind =]
lemma LabSample.arrival_apply (s : LabSample) :
    s.arrival = s.regTime + s.transportTime := rfl

/-- Completion time `batchStart + δ + s.procTime` (`C_j = S^B + δ + p_j`) of sample `s` assigned
to a batch starting at `batchStart` with cycle time `δ`. -/
def LabSample.completion (s : LabSample) (batchStart δ : ℝ) : ℝ :=
  batchStart + δ + s.procTime

lemma LabSample.completion_def (s : LabSample) (batchStart δ : ℝ) :
    s.completion batchStart δ = batchStart + δ + s.procTime := rfl

@[simp, grind =]
lemma LabSample.completion_apply (s : LabSample) (batchStart δ : ℝ) :
    s.completion batchStart δ = batchStart + δ + s.procTime := rfl

/-- Draw-to-report patient turnaround time `C - s.regTime` (`TAT_j = C_j - \hat{r}_j`). -/
def LabSample.patientTAT (s : LabSample) (C : ℝ) : ℝ :=
  C - s.regTime

lemma LabSample.patientTAT_def (s : LabSample) (C : ℝ) :
    s.patientTAT C = C - s.regTime := rfl

@[simp, grind =]
lemma LabSample.patientTAT_apply (s : LabSample) (C : ℝ) :
    s.patientTAT C = C - s.regTime := rfl

/-- Laboratory turnaround time `C - s.arrival` (`C_j - \hat{a}_j`). -/
def LabSample.labTAT (s : LabSample) (C : ℝ) : ℝ :=
  C - s.arrival

lemma LabSample.labTAT_def (s : LabSample) (C : ℝ) :
    s.labTAT C = C - s.arrival := rfl

@[simp, grind =]
lemma LabSample.labTAT_apply (s : LabSample) (C : ℝ) :
    s.labTAT C = C - s.arrival := rfl

/-- Pre-centrifuge buffer waiting time `batchStart - s.arrival` (`ω_j = S^B - \hat{a}_j`). -/
def LabSample.waitTime (s : LabSample) (batchStart : ℝ) : ℝ :=
  batchStart - s.arrival

lemma LabSample.waitTime_def (s : LabSample) (batchStart : ℝ) :
    s.waitTime batchStart = batchStart - s.arrival := rfl

@[simp, grind =]
lemma LabSample.waitTime_apply (s : LabSample) (batchStart : ℝ) :
    s.waitTime batchStart = batchStart - s.arrival := rfl

/-- Physical regularity of a sample's timing parameters: nonnegative registration, transportation,
and analytical processing durations. -/
def IsSampleTimingRegular (s : LabSample) : Prop :=
  0 ≤ s.regTime ∧ 0 ≤ s.transportTime ∧ 0 ≤ s.procTime

lemma isSampleTimingRegular_def (s : LabSample) :
    IsSampleTimingRegular s =
      (0 ≤ s.regTime ∧ 0 ≤ s.transportTime ∧ 0 ≤ s.procTime) := rfl

@[simp, grind =]
lemma isSampleTimingRegular_iff (s : LabSample) :
    IsSampleTimingRegular s ↔
      0 ≤ s.regTime ∧ 0 ≤ s.transportTime ∧ 0 ≤ s.procTime := Iff.rfl

/-- Parallel analytical processing-time estimate `max { m | m ∈ methods }` (defaulting to `0` on
an empty method list). -/
noncomputable def longestMethodProcTime (methods : List ℝ) : ℝ :=
  methods.foldr max 0

lemma longestMethodProcTime_def (methods : List ℝ) :
    longestMethodProcTime methods = methods.foldr max 0 := rfl

@[simp]
lemma longestMethodProcTime_nil : longestMethodProcTime [] = 0 := rfl

@[simp]
lemma longestMethodProcTime_cons (m : ℝ) (ms : List ℝ) :
    longestMethodProcTime (m :: ms) = max m (longestMethodProcTime ms) := rfl

/-- `longestMethodProcTime methods` is nonnegative for any method list. -/
lemma longestMethodProcTime_nonneg (methods : List ℝ) : 0 ≤ longestMethodProcTime methods := by
  induction methods with
  | nil => simp
  | cons m ms ih => simp [le_max_of_le_right ih]

/-- Every method processing time in `methods` is bounded above by `longestMethodProcTime methods`.
-/
lemma le_longestMethodProcTime {methods : List ℝ} {m : ℝ} (hm : m ∈ methods) :
    m ≤ longestMethodProcTime methods := by
  induction methods with
  | nil => simp at hm
  | cons a ms ih =>
    rcases List.mem_cons.mp hm with rfl | hms
    · exact le_max_left _ _
    · exact (ih hms).trans (le_max_right _ _)

/-- For a nonempty list of nonnegative method processing times, `longestMethodProcTime methods` is
attained by an element of `methods`. -/
lemma exists_mem_eq_longestMethodProcTime {methods : List ℝ} (hne : methods ≠ [])
    (hnonneg : ∀ m ∈ methods, 0 ≤ m) :
    ∃ m ∈ methods, longestMethodProcTime methods = m := by
  induction methods with
  | nil => exact absurd rfl hne
  | cons a ms ih =>
    cases ms with
    | nil =>
      refine ⟨a, by simp, ?_⟩
      simp only [longestMethodProcTime_cons, longestMethodProcTime_nil]
      exact max_eq_left (hnonneg a (by simp))
    | cons b ms' =>
      obtain ⟨m₀, hm₀, hm₀eq⟩ := ih (List.cons_ne_nil b ms') fun x hx ↦
        hnonneg x (List.mem_cons_of_mem a hx)
      rcases max_choice a (longestMethodProcTime (b :: ms')) with hL | hR
      · exact ⟨a, by simp, hL⟩
      · exact ⟨m₀, List.mem_cons_of_mem a hm₀, hR.trans hm₀eq⟩

end LabSample

/-! ### Discrete-event simulation state and control actions -/

section DES

/-- Discrete-event simulation event categories in Section 4.1 (Figure 4.1). -/
inductive DESEventKind (J : Type*) : Type _
  | sampleRegistered (j : J)
  | sampleArrived (j : J)
  | customWakeup (targetTime : ℝ)
  | centrifugeDone

/-- Timestamped event processed by the DES policy loop. -/
@[ext]
structure DESEvent (J : Type*) where
  /-- Occurrence time of the event. -/
  time : ℝ
  /-- Category and payload of the event. -/
  kind : DESEventKind J

/-- Snapshot of the laboratory discrete-event simulator at time `now`. -/
@[ext]
structure DESState (J : Type*) where
  /-- Current simulation clock `t`. -/
  now : ℝ
  /-- Start time of the most recent centrifuge batch (`S^B_0`, or `≤ -δ` if never run). -/
  lastBatchStart : ℝ
  /-- Whether the centrifuge has run at least once before `now`. -/
  hasStartedOnce : Bool
  /-- Available samples physically waiting in the laboratory buffer (`V_t` union non-vitals). -/
  available : List J
  /-- Samples currently registered in the LIS and in transit (`\overline{V}_t` union non-vitals).
  -/
  inTransit : List J

/-- Control decision returned by a centrifuge dispatching policy upon a DES event. -/
inductive DispatchAction (J : Type*) : Type _
  | wait
  | scheduleWakeup (wakeupTime : ℝ)
  | startBatch (batch : List J)

end DES

/-! ### Piecewise-linear CDF and optimization variable records -/

section OptimizationVars

/-- Piecewise-linear empirical cumulative distribution function specified by parallel lists of knot
abscissas `xs` and ordinates `ys`. -/
@[ext]
structure PiecewiseLinearCdf where
  /-- Strictly increasing knot abscissas (`S^B_1 - \hat{r}_j`). -/
  xs : List ℝ
  /-- Nondecreasing knot probability values in `[0, 1]`. -/
  ys : List ℝ

/-- Admissibility condition for a piecewise-linear empirical CDF knot table. -/
def IsPiecewiseLinearCdf (c : PiecewiseLinearCdf) : Prop :=
  c.xs ≠ [] ∧
    c.xs.length = c.ys.length ∧
    c.xs.Pairwise (· < ·) ∧
    c.ys.Pairwise (· ≤ ·) ∧
    (∀ y ∈ c.ys, 0 ≤ y ∧ y ≤ 1) ∧
    c.ys.head? = some 0 ∧
    c.ys.getLast? = some 1

lemma isPiecewiseLinearCdf_def (c : PiecewiseLinearCdf) :
    IsPiecewiseLinearCdf c =
      (c.xs ≠ [] ∧ c.xs.length = c.ys.length ∧ c.xs.Pairwise (· < ·) ∧
        c.ys.Pairwise (· ≤ ·) ∧ (∀ y ∈ c.ys, 0 ≤ y ∧ y ≤ 1) ∧
        c.ys.head? = some 0 ∧ c.ys.getLast? = some 1) := rfl

@[simp, grind =]
lemma isPiecewiseLinearCdf_iff (c : PiecewiseLinearCdf) :
    IsPiecewiseLinearCdf c ↔
      (c.xs ≠ [] ∧ c.xs.length = c.ys.length ∧ c.xs.Pairwise (· < ·) ∧
        c.ys.Pairwise (· ≤ ·) ∧ (∀ y ∈ c.ys, 0 ≤ y ∧ y ≤ 1) ∧
        c.ys.head? = some 0 ∧ c.ys.getLast? = some 1) := Iff.rfl

/-- Decision variables of the two-batch stochastic MIQP `(4.1)–(4.24)` for available vital indices
`ιV` and transiting vital indices `ιVb`. -/
@[ext]
structure StochasticMIQPVars (ιV ιVb : Type*) where
  /-- Planned start time of the next centrifuge batch (`S^B_1`). -/
  sb1 : ℝ
  /-- Planned start time of the second centrifuge batch (`S^B_2`). -/
  sb2 : ℝ
  /-- Binary indicator that available vital sample `j` enters batch 1 (`y_{j,1}`). -/
  y1 : ιV → ℝ
  /-- Binary indicator that available vital sample `j` enters batch 2 (`y_{j,2}`). -/
  y2 : ιV → ℝ
  /-- Completion time of available vital sample `j` (`C_j`). -/
  C : ιV → ℝ
  /-- Soft-deadline violation slack for available vital sample `j` (`\xi_j`). -/
  xi : ιV → ℝ
  /-- Binary indicator postponing transiting vital sample `j` to batch 2 (`\overline{y}_{j,2}`).
  -/
  yb2 : ιVb → ℝ
  /-- Unconditioned arrival probability of transiting vital sample `j` before batch 1
  (`\mathrm{Pr}\{j \text{ in batch } 1\}`). -/
  pr1 : ιVb → ℝ
  /-- Unconditioned arrival probability of transiting vital sample `j` for batch 2
  (`\mathrm{Pr}\{j \text{ in batch } 2\}`). -/
  pr2 : ιVb → ℝ
  /-- Decision-conditioned inclusion probability of transiting vital sample `j` in batch 1
  (`\overline{\mathrm{Pr}}\{j \text{ in batch } 1\}`). -/
  prp1 : ιVb → ℝ
  /-- Decision-conditioned inclusion probability of transiting vital sample `j` in batch 2
  (`\overline{\mathrm{Pr}}\{j \text{ in batch } 2\}`). -/
  prp2 : ιVb → ℝ
  /-- Soft-deadline violation slack for transiting vital sample `j` (`\overline{\xi}_j`). -/
  xib : ιVb → ℝ

/-- Decision variables of the offline perfect-knowledge batching MILP `(A.1)–(A.8)` for sample
indices `ι` and batch count `B`. -/
@[ext]
structure OfflineMILPVars (ι : Type*) (B : ℕ) where
  /-- Binary indicator assigning sample `j` to batch `b` (`y_{j,b}`). -/
  y : ι → Fin B → ℝ
  /-- Sample completion time (`C_j`). -/
  C : ι → ℝ
  /-- Batch start times (`S^B_b`). -/
  S : Fin B → ℝ

end OptimizationVars

end Papers.arxiv_2512_06820
