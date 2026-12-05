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

public import PaperLib.Optimization.Scheduling.ParallelBatch
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2512_06820.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Statement, Fixed-Schedule Bounds, and Multi-Day Decoupling

Formalization of Section 3, the fixed-schedule example (Figure 3.2), tardiness objectives
(Section 5.3), the fast-centrifuge timing bound (Section 5.5), and multi-day horizon decoupling
(Section 5.4) of `arXiv:2512.06820v2`.

## Main declarations

- `patientTAT_eq_transportTime_add_labTAT`, `patientTAT_eq_decomp`: patient vs. lab TAT identities
  (Figure 2.1).
- `sampleTardiness`, `sampleTardiness_zero_eq_patientTAT`, `sum_sampleTardiness_zero`: virtual
  due-date tardiness reduction at `β = 0`.
- `IsSampleScheduleFeasible`, `scheduleCompletion`, `schedulePatientTAT`, `totalPatientTAT`,
  `maxPatientTAT`, `totalPatientTAT_eq_sum_completion_sub`: equivalence between total patient TAT
  minimization and total completion-time minimization.
- `fixedGridNext`, `fixedGridNext_mem_Ico`, `fixedScheduleWait_lt_cycleTime`,
  `fixedScheduleExWitness`: fixed-schedule waiting bounds and the exact five-sample example from
  Figure 3.2 showing arrival-triggered batching strictly outperforms fixed grid scheduling
  (`720 < 2520` s total buffer wait).
- `multiday_sum_decoupling`, `multiday_max_decoupling`, `multiday_decoupling_witness`: exact
  day-by-day decomposition of optimal total and maximum patient TAT under an inter-day gap,
  with a joint-hypothesis non-vacuity witness on `Fin 2 ⊕ Fin 2`.

## Source correspondence

- Section 3, Figure 2.1, Figure 3.2 (`main_arxiv.tex` L174–222, L313–441).
- Section 5.3 (`main_arxiv.tex` L1099–1107, L1160).
- Section 5.4 (`main_arxiv.tex` L1180–1182).
- Section 5.5 (`main_arxiv.tex` L1308–1310).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

open Scheduling

/-! ### Sample timing decompositions and tardiness objectives -/

section TimingIdentities

/-- Arrival time minus registration time recovers sample transportation time. -/
theorem arrival_sub_regTime (s : LabSample) : s.arrival - s.regTime = s.transportTime := by
  rw [LabSample.arrival_apply]
  ring

/-- Laboratory TAT of a centrifuged sample equals buffer wait plus cycle duration plus analytical
processing time. -/
theorem labTAT_eq_waitTime_add (s : LabSample) (batchStart δ : ℝ) :
    s.labTAT (s.completion batchStart δ) = s.waitTime batchStart + δ + s.procTime := by
  rw [LabSample.labTAT_apply, LabSample.completion_apply, LabSample.waitTime_apply]
  ring

/-- Patient TAT decomposes as transportation time plus laboratory TAT. -/
theorem patientTAT_eq_transportTime_add_labTAT (s : LabSample) (C : ℝ) :
    s.patientTAT C = s.transportTime + s.labTAT C := by
  rw [LabSample.patientTAT_apply, LabSample.labTAT_apply, LabSample.arrival_apply]
  ring

/-- Patient TAT decomposes into transport time, pre-centrifuge buffer wait, cycle duration `δ`,
and analytical processing time `p_j`. -/
theorem patientTAT_eq_decomp (s : LabSample) (batchStart δ : ℝ) :
    s.patientTAT (s.completion batchStart δ) =
      s.transportTime + s.waitTime batchStart + δ + s.procTime := by
  rw [patientTAT_eq_transportTime_add_labTAT, labTAT_eq_waitTime_add]
  ring

/-- Arrival at or before `batchStart` gives nonnegative wait time and lower-bounds patient TAT by
`transportTime + δ + procTime`. -/
theorem waitTime_nonneg_and_patientTAT_ge {s : LabSample} {batchStart : ℝ} (δ : ℝ)
    (harr : s.arrival ≤ batchStart) :
    0 ≤ s.waitTime batchStart ∧
      s.transportTime + δ + s.procTime ≤ s.patientTAT (s.completion batchStart δ) := by
  have hw : 0 ≤ s.waitTime batchStart := by
    rw [LabSample.waitTime_apply]
    linarith
  refine ⟨hw, ?_⟩
  rw [patientTAT_eq_decomp]
  linarith

/-- Virtual due-date tardiness `max 0 (TAT_j - β)` for virtual slack `β` (Section 5.3). -/
noncomputable def sampleTardiness (s : LabSample) (C β : ℝ) : ℝ :=
  max 0 (s.patientTAT C - β)

lemma sampleTardiness_def (s : LabSample) (C β : ℝ) :
    sampleTardiness s C β = max 0 (s.patientTAT C - β) := rfl

@[simp, grind =]
lemma sampleTardiness_apply (s : LabSample) (C β : ℝ) :
    sampleTardiness s C β = max 0 (s.patientTAT C - β) := rfl

/-- When `β = 0` and completion respects registration (`s.regTime ≤ C`), tardiness reduces
identically to patient TAT (`L1160`). -/
theorem sampleTardiness_zero_eq_patientTAT {s : LabSample} {C : ℝ} (hC : s.regTime ≤ C) :
    sampleTardiness s C 0 = s.patientTAT C := by
  rw [sampleTardiness_apply, sub_zero, max_eq_right]
  rw [LabSample.patientTAT_apply]
  linarith

/-- Total tardiness with `β = 0` over any set of post-registration completions equals total patient
TAT (`L1160`). -/
theorem sum_sampleTardiness_zero {ι : Type*} (s : Finset ι) (sample : ι → LabSample)
    (C : ι → ℝ) (hC : ∀ j ∈ s, (sample j).regTime ≤ C j) :
    ∑ j ∈ s, sampleTardiness (sample j) (C j) 0 = ∑ j ∈ s, (sample j).patientTAT (C j) :=
  Finset.sum_congr rfl fun j hj ↦ sampleTardiness_zero_eq_patientTAT (hC j hj)

/-- Virtual due-date tardiness is antitone in the slack `β`. -/
theorem sampleTardiness_antitone (s : LabSample) (C : ℝ) :
    Antitone (fun β ↦ sampleTardiness s C β) := by
  intro β₁ β₂ hβ
  change sampleTardiness s C β₂ ≤ sampleTardiness s C β₁
  rw [sampleTardiness_apply, sampleTardiness_apply]
  exact max_le_max le_rfl (sub_le_sub_left hβ _)

end TimingIdentities

/-! ### Batch schedule objectives and completion-time equivalence -/

section ScheduleObjectives

variable {ι : Type*}

/-- Completion time `C_j = sched.jobStart j + δ + p_j` induced by batch schedule `sched`. -/
def scheduleCompletion (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) : ℝ :=
  (sample j).completion (sched.jobStart j) δ

lemma scheduleCompletion_def (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) :
    scheduleCompletion sample δ sched j = (sample j).completion (sched.jobStart j) δ := rfl

@[simp, grind =]
lemma scheduleCompletion_apply (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) :
    scheduleCompletion sample δ sched j = (sample j).completion (sched.jobStart j) δ := rfl

/-- Patient TAT `C_j - r_j` of sample `j` induced by batch schedule `sched`. -/
def schedulePatientTAT (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) : ℝ :=
  (sample j).patientTAT (scheduleCompletion sample δ sched j)

lemma schedulePatientTAT_def (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) :
    schedulePatientTAT sample δ sched j =
      (sample j).patientTAT (scheduleCompletion sample δ sched j) := rfl

@[simp, grind =]
lemma schedulePatientTAT_apply (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (j : ι) :
    schedulePatientTAT sample δ sched j =
      (sample j).patientTAT (scheduleCompletion sample δ sched j) := rfl

/-- Feasibility of a `Scheduling.BatchSchedule ι` for clinical samples `sample` and centrifuge
specification `spec`: batch release times are sample arrival times `a_j = r_j + τ_j`, cycles are
separated by `spec.cycleTime`, and every batch holds at most `spec.capacity` samples. -/
def IsSampleScheduleFeasible [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (sched : BatchSchedule ι) : Prop :=
  IsBatchFeasible (fun j ↦ (sample j).arrival) spec.cycleTime spec.capacity sched

lemma isSampleScheduleFeasible_def [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (sched : BatchSchedule ι) :
    IsSampleScheduleFeasible sample spec sched =
      IsBatchFeasible (fun j ↦ (sample j).arrival) spec.cycleTime spec.capacity sched := rfl

@[simp, grind =]
lemma isSampleScheduleFeasible_iff [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (sched : BatchSchedule ι) :
    IsSampleScheduleFeasible sample spec sched ↔
      IsBatchFeasible (fun j ↦ (sample j).arrival) spec.cycleTime spec.capacity sched := Iff.rfl

/-- Total patient TAT `∑ j, TAT_j` under batch schedule `sched`. -/
def totalPatientTAT [Fintype ι] (sample : ι → LabSample) (δ : ℝ) (sched : BatchSchedule ι) : ℝ :=
  ∑ j : ι, schedulePatientTAT sample δ sched j

lemma totalPatientTAT_def [Fintype ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) :
    totalPatientTAT sample δ sched = ∑ j : ι, schedulePatientTAT sample δ sched j := rfl

/-- Maximum patient TAT `max_j TAT_j` across nonempty sample index type `ι`. -/
noncomputable def maxPatientTAT [Fintype ι] [Nonempty ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (schedulePatientTAT sample δ sched)

lemma maxPatientTAT_def [Fintype ι] [Nonempty ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) :
    maxPatientTAT sample δ sched =
      Finset.univ.sup' Finset.univ_nonempty (schedulePatientTAT sample δ sched) := rfl

/-- Each sample's patient TAT is at most `maxPatientTAT`. -/
lemma schedulePatientTAT_le_maxPatientTAT [Fintype ι] [Nonempty ι] (sample : ι → LabSample)
    (δ : ℝ) (sched : BatchSchedule ι) (j : ι) :
    schedulePatientTAT sample δ sched j ≤ maxPatientTAT sample δ sched := by
  rw [maxPatientTAT_def]
  exact Finset.le_sup' (schedulePatientTAT sample δ sched) (Finset.mem_univ j)

/-- Characterization `maxPatientTAT sample δ sched ≤ c ↔ ∀ j, schedulePatientTAT ... j ≤ c`. -/
theorem maxPatientTAT_le_iff [Fintype ι] [Nonempty ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (c : ℝ) :
    maxPatientTAT sample δ sched ≤ c ↔ ∀ j : ι, schedulePatientTAT sample δ sched j ≤ c := by
  rw [maxPatientTAT_def, Finset.sup'_le_iff]
  simp

/-- Minimizing total patient TAT is equivalent to minimizing total completion time `∑ C_j`
(Equation `(A.1)`, `L1464`), differing only by the fixed constant `∑ j, (sample j).regTime`. -/
theorem totalPatientTAT_eq_sum_completion_sub [Fintype ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) :
    totalPatientTAT sample δ sched =
      (∑ j : ι, scheduleCompletion sample δ sched j) - ∑ j : ι, (sample j).regTime := by
  rw [totalPatientTAT_def]
  simp_rw [schedulePatientTAT_apply, LabSample.patientTAT_apply, Finset.sum_sub_distrib]

/-- Total patient TAT decomposes cleanly into `sched.totalJobEnd δ` plus processing minus
registration constants. -/
theorem totalPatientTAT_eq_totalJobEnd_add_sub [Fintype ι] (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) :
    totalPatientTAT sample δ sched =
      sched.totalJobEnd δ + (∑ j : ι, (sample j).procTime) - ∑ j : ι, (sample j).regTime := by
  rw [totalPatientTAT_eq_sum_completion_sub, BatchSchedule.totalJobEnd_def]
  have hsum : ∑ j : ι, scheduleCompletion sample δ sched j =
      (∑ j : ι, sched.jobEnd δ j) + ∑ j : ι, (sample j).procTime := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [scheduleCompletion_apply, LabSample.completion_apply, BatchSchedule.jobEnd_apply]
  rw [hsum]

/-- Lower bound on any feasible schedule's patient TAT from arrival, cycle duration, and method
processing time. -/
theorem sample_arrival_add_le_patientTAT [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} {sched : BatchSchedule ι}
    (hfeas : IsSampleScheduleFeasible sample spec sched) (j : ι) :
    (sample j).transportTime + spec.cycleTime + (sample j).procTime ≤
      schedulePatientTAT sample spec.cycleTime sched j := by
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas
  have hj := hfeas.2.1 j
  rw [LabSample.arrival_apply] at hj
  rw [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
    LabSample.completion_apply]
  linarith

end ScheduleObjectives

/-! ### Fixed-schedule policy waiting bounds and Section 3 counterexample -/

section FixedSchedule

/-- Next fixed-grid start time `t₀ + ⌈(a - t₀) / δ⌉ * δ ≥ a` for a fixed-schedule centrifuge
running on uniform grid `t₀ + k * δ` (`k ∈ ℤ`). -/
noncomputable def fixedGridNext (t₀ δ a : ℝ) : ℝ :=
  t₀ + (Int.ceil ((a - t₀) / δ) : ℝ) * δ

lemma fixedGridNext_def (t₀ δ a : ℝ) :
    fixedGridNext t₀ δ a = t₀ + (Int.ceil ((a - t₀) / δ) : ℝ) * δ := rfl

/-- When `0 < δ`, `fixedGridNext t₀ δ a` lies in `[a, a + δ)`. -/
theorem fixedGridNext_mem_Ico (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    a ≤ fixedGridNext t₀ δ a ∧ fixedGridNext t₀ δ a < a + δ := by
  rw [fixedGridNext_def]
  have h1 : (a - t₀) / δ ≤ (Int.ceil ((a - t₀) / δ) : ℝ) := Int.le_ceil _
  have h2 : (Int.ceil ((a - t₀) / δ) : ℝ) < (a - t₀) / δ + 1 := Int.ceil_lt_add_one _
  have hmul1 : a - t₀ ≤ (Int.ceil ((a - t₀) / δ) : ℝ) * δ := by
    have := (div_le_iff₀ hδ).mp h1
    linarith
  have hmul2 : (Int.ceil ((a - t₀) / δ) : ℝ) * δ < a - t₀ + δ := by
    have := mul_lt_mul_of_pos_right h2 hδ
    rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Any grid point `t₀ + (k : ℤ) * δ` at or after `a` is at least `fixedGridNext t₀ δ a`. -/
theorem fixedGridNext_le_grid (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (k : ℤ)
    (hk : a ≤ t₀ + (k : ℝ) * δ) :
    fixedGridNext t₀ δ a ≤ t₀ + (k : ℝ) * δ := by
  rw [fixedGridNext_def]
  have hkdiv : (a - t₀) / δ ≤ (k : ℝ) := (div_le_iff₀ hδ).mpr (by linarith)
  have hkint : Int.ceil ((a - t₀) / δ) ≤ k := Int.ceil_le.mpr hkdiv
  have hcast : (Int.ceil ((a - t₀) / δ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkint
  nlinarith

/-- Buffer waiting time `fixedGridNext t₀ δ s.arrival - s.arrival` under a fixed-schedule
centrifuge is strictly less than `δ` (Section 5.5, `L1309`). -/
theorem fixedScheduleWait_lt_cycleTime (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (s : LabSample) :
    0 ≤ s.waitTime (fixedGridNext t₀ δ s.arrival) ∧
      s.waitTime (fixedGridNext t₀ δ s.arrival) < δ := by
  rw [LabSample.waitTime_apply]
  have h := fixedGridNext_mem_Ico t₀ hδ s.arrival
  exact ⟨by linarith, by linarith⟩

/-- Fast-centrifuge advantage bound (Section 5.5, `L1309`): for fixed-schedule runs, any
buffer waiting relative to immediate arrival processing is strictly below `δ`. -/
theorem fixedSchedulePatientTAT_sub_noWait_lt (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (s : LabSample) :
    s.patientTAT (s.completion (fixedGridNext t₀ δ s.arrival) δ) -
        s.patientTAT (s.completion s.arrival δ) < δ := by
  rw [patientTAT_eq_decomp, patientTAT_eq_decomp, LabSample.waitTime_apply,
    LabSample.waitTime_apply, sub_self]
  have h := (fixedGridNext_mem_Ico t₀ hδ s.arrival).2
  linarith

private lemma sum_fin_five (f : Fin 5 → ℝ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Exact five-sample Figure 3.2 example (`main_arxiv.tex` L398–441): samples arriving at
`4, 8, 18, 21, 37` min (`240, 480, 1080, 1260, 2220` s) under the fixed schedule starting at
`t₀ = 5` min (`300` s) with `δ = 15` min (`900` s) incur fixed starts `[5, 20, 20, 35, 50]` min and
total buffer waiting time `2520` s (`42` min), whereas a feasible arrival-triggered batch schedule
achieves `720` s (`12` min) total waiting time. -/
theorem fixedScheduleExWitness :
    let arr : Fin 5 → ℝ := fun i ↦
      match i with | 0 => 240 | 1 => 480 | 2 => 1080 | 3 => 1260 | 4 => 2220
    let sample : Fin 5 → LabSample := fun i ↦
      { regTime := 0, transportTime := arr i, procTime := 0, priority := .routine, ward := 0 }
    let fixStarts : Fin 5 → ℝ := fun i ↦ fixedGridNext 300 900 (sample i).arrival
    (fixStarts 0 = 300 ∧ fixStarts 1 = 1200 ∧ fixStarts 2 = 1200 ∧
        fixStarts 3 = 2100 ∧ fixStarts 4 = 3000) ∧
      (∑ i : Fin 5, (sample i).waitTime (fixStarts i) = 2520) ∧
      ∃ sched : BatchSchedule (Fin 5),
        IsSampleScheduleFeasible sample dxA5000Spec sched ∧
          ∑ i : Fin 5, (sample i).waitTime (sched.jobStart i) = 720 := by
  intro arr sample fixStarts
  have harr_eq : ∀ i, (sample i).arrival = arr i := fun i ↦ by
    simp [sample, LabSample.arrival_apply]
  have hf0 : fixStarts 0 = 300 := by
    simp only [fixStarts, fixedGridNext_def, harr_eq, arr]
    have hc : Int.ceil ((240 - 300 : ℝ) / 900) = 0 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]
    norm_num
  have hf1 : fixStarts 1 = 1200 := by
    simp only [fixStarts, fixedGridNext_def, harr_eq, arr]
    have hc : Int.ceil ((480 - 300 : ℝ) / 900) = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]
    norm_num
  have hf2 : fixStarts 2 = 1200 := by
    simp only [fixStarts, fixedGridNext_def, harr_eq, arr]
    have hc : Int.ceil ((1080 - 300 : ℝ) / 900) = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]
    norm_num
  have hf3 : fixStarts 3 = 2100 := by
    simp only [fixStarts, fixedGridNext_def, harr_eq, arr]
    have hc : Int.ceil ((1260 - 300 : ℝ) / 900) = 2 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]
    norm_num
  have hf4 : fixStarts 4 = 3000 := by
    simp only [fixStarts, fixedGridNext_def, harr_eq, arr]
    have hc : Int.ceil ((2220 - 300 : ℝ) / 900) = 3 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]
    norm_num
  refine ⟨⟨hf0, hf1, hf2, hf3, hf4⟩, ?_, ?_⟩
  · rw [sum_fin_five]
    simp only [LabSample.waitTime_apply, hf0, hf1, hf2, hf3, hf4, harr_eq, arr]
    norm_num
  · let sched : BatchSchedule (Fin 5) :=
      { numBatches := 3
        start := fun b ↦ match b with | 0 => 480 | 1 => 1380 | 2 => 2280
        assign := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 }
    refine ⟨sched, ?_, ?_⟩
    · rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
      refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [sched, dxA5000Spec_cycleTime] <;> norm_num
      · fin_cases j <;> simp [sched, BatchSchedule.jobStart_apply] <;> norm_num
      · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
        fin_cases b <;> exact le_trans (Finset.card_le_univ _) (by decide)
    · rw [sum_fin_five]
      simp only [LabSample.waitTime_apply, BatchSchedule.jobStart_apply, sched, harr_eq, arr]
      norm_num

end FixedSchedule

/-! ### Multi-day decoupling under inter-day arrival gaps -/

section MultiDayDecoupling

/-- Restriction of a schedule on `ι₁ ⊕ ι₂` to the left component `ι₁`. -/
def restrictLeft {ι₁ ι₂ : Type*} (sched : BatchSchedule (ι₁ ⊕ ι₂)) : BatchSchedule ι₁ where
  numBatches := sched.numBatches
  start := sched.start
  assign := fun j ↦ sched.assign (Sum.inl j)

/-- Restriction of a schedule on `ι₁ ⊕ ι₂` to the right component `ι₂`. -/
def restrictRight {ι₁ ι₂ : Type*} (sched : BatchSchedule (ι₁ ⊕ ι₂)) : BatchSchedule ι₂ where
  numBatches := sched.numBatches
  start := sched.start
  assign := fun j ↦ sched.assign (Sum.inr j)

/-- Disjoint chronological concatenation of day-1 and day-2 schedules. -/
def concatSchedules {ι₁ ι₂ : Type*} (s₁ : BatchSchedule ι₁) (s₂ : BatchSchedule ι₂) :
    BatchSchedule (ι₁ ⊕ ι₂) where
  numBatches := s₁.numBatches + s₂.numBatches
  start := fun b ↦
    if h : b.1 < s₁.numBatches then s₁.start ⟨b.1, h⟩
    else s₂.start ⟨b.1 - s₁.numBatches, by omega⟩
  assign := fun j ↦ match j with
    | Sum.inl j₁ => ⟨(s₁.assign j₁).1, Nat.lt_add_right s₂.numBatches (s₁.assign j₁).isLt⟩
    | Sum.inr j₂ => ⟨s₁.numBatches + (s₂.assign j₂).1, by omega⟩

private lemma isSampleScheduleFeasible_restrictLeft {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec} {sched : BatchSchedule (ι₁ ⊕ ι₂)}
    (h : IsSampleScheduleFeasible sample spec sched) :
    IsSampleScheduleFeasible (sample ∘ Sum.inl) spec (restrictLeft sched) := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at h ⊢
  refine ⟨h.1, fun j ↦ h.2.1 (Sum.inl j), fun b ↦ ?_⟩
  let b' : Fin sched.numBatches := b
  have hinj : Function.Injective (Sum.inl : ι₁ → ι₁ ⊕ ι₂) := Sum.inl_injective
  have hsub : (Finset.univ.filter fun j : ι₁ ↦ (restrictLeft sched).assign j = b).map
      ⟨Sum.inl, hinj⟩ ⊆ Finset.univ.filter fun j : ι₁ ⊕ ι₂ ↦ sched.assign j = b' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simpa [restrictLeft, b'] using (Finset.mem_filter.mp hj).2
  have hcard : (restrictLeft sched).batchLoad b ≤ sched.batchLoad b' := by
    rw [BatchSchedule.batchLoad_def, BatchSchedule.batchLoad_def]
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact hcard.trans (h.2.2 b')

private lemma isSampleScheduleFeasible_restrictRight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec} {sched : BatchSchedule (ι₁ ⊕ ι₂)}
    (h : IsSampleScheduleFeasible sample spec sched) :
    IsSampleScheduleFeasible (sample ∘ Sum.inr) spec (restrictRight sched) := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at h ⊢
  refine ⟨h.1, fun j ↦ h.2.1 (Sum.inr j), fun b ↦ ?_⟩
  let b' : Fin sched.numBatches := b
  have hinj : Function.Injective (Sum.inr : ι₂ → ι₁ ⊕ ι₂) := Sum.inr_injective
  have hsub : (Finset.univ.filter fun j : ι₂ ↦ (restrictRight sched).assign j = b).map
      ⟨Sum.inr, hinj⟩ ⊆ Finset.univ.filter fun j : ι₁ ⊕ ι₂ ↦ sched.assign j = b' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simpa [restrictRight, b'] using (Finset.mem_filter.mp hj).2
  have hcard : (restrictRight sched).batchLoad b ≤ sched.batchLoad b' := by
    rw [BatchSchedule.batchLoad_def, BatchSchedule.batchLoad_def]
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact hcard.trans (h.2.2 b')

private lemma isSampleScheduleFeasible_concatSchedules {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec}
    {s₁ : BatchSchedule ι₁} {s₂ : BatchSchedule ι₂}
    (h₁ : IsSampleScheduleFeasible (sample ∘ Sum.inl) spec s₁)
    (h₂ : IsSampleScheduleFeasible (sample ∘ Sum.inr) spec s₂)
    (hgap : ∀ b₁ : Fin s₁.numBatches, ∀ b₂ : Fin s₂.numBatches,
      s₁.start b₁ + spec.cycleTime ≤ s₂.start b₂) :
    IsSampleScheduleFeasible sample spec (concatSchedules s₁ s₂) := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at h₁ h₂ ⊢
  have hnum : (concatSchedules s₁ s₂).numBatches = s₁.numBatches + s₂.numBatches := rfl
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
  · have hiLt : i.1 < s₁.numBatches + s₂.numBatches := hnum ▸ i.isLt
    have hjLt : j.1 < s₁.numBatches + s₂.numBatches := hnum ▸ j.isLt
    dsimp [concatSchedules]
    split_ifs with hi hj hj
    · exact h₁.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.mk_lt_mk.mpr hij)
    · exact hgap ⟨i.1, hi⟩ ⟨j.1 - s₁.numBatches, by omega⟩
    · have hijVal : i.1 < j.1 := hij
      omega
    · exact h₂.1 ⟨i.1 - s₁.numBatches, by omega⟩ ⟨j.1 - s₁.numBatches, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
  · cases j with
    | inl j₁ =>
      have hlt : (s₁.assign j₁).1 < s₁.numBatches := (s₁.assign j₁).isLt
      have hjs : (concatSchedules s₁ s₂).jobStart (Sum.inl j₁) = s₁.jobStart j₁ := by
        simp [BatchSchedule.jobStart_apply, concatSchedules, hlt]
      rw [hjs]; exact h₁.2.1 j₁
    | inr j₂ =>
      have hnlt : ¬ (s₁.numBatches + (s₂.assign j₂).1 < s₁.numBatches) := by omega
      have hjs : (concatSchedules s₁ s₂).jobStart (Sum.inr j₂) = s₂.jobStart j₂ := by
        simp [BatchSchedule.jobStart_apply, concatSchedules, hnlt]
      rw [hjs]; exact h₂.2.1 j₂
  · rw [BatchSchedule.batchLoad_def]
    have hbLt : b.1 < s₁.numBatches + s₂.numBatches := hnum ▸ b.isLt
    by_cases hb : b.1 < s₁.numBatches
    · let b₁ : Fin s₁.numBatches := ⟨b.1, hb⟩
      have hset : Finset.univ.filter (fun j : ι₁ ⊕ ι₂ ↦ (concatSchedules s₁ s₂).assign j = b) =
          (Finset.univ.filter fun j₁ : ι₁ ↦ s₁.assign j₁ = b₁).map
            ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (j₁ | j₂)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
          constructor <;> intro hmem
          · have hval := congrArg Fin.val hmem
            change (s₁.assign j₁).1 = b.1 at hval
            exact Fin.ext hval
          · have hval := congrArg Fin.val hmem
            change (s₁.assign j₁).1 = b.1 at hval
            exact Fin.ext (by change (s₁.assign j₁).1 = b.1; exact hval)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hmem
            have hval := congrArg Fin.val hmem
            simp only [concatSchedules] at hval
            omega
          · rintro ⟨_, _, hc⟩
            cases hc
      rw [hset, Finset.card_map, ← BatchSchedule.batchLoad_def]
      exact h₁.2.2 b₁
    · let b₂ : Fin s₂.numBatches := ⟨b.1 - s₁.numBatches, by omega⟩
      have hset : Finset.univ.filter (fun j : ι₁ ⊕ ι₂ ↦ (concatSchedules s₁ s₂).assign j = b) =
          (Finset.univ.filter fun j₂ : ι₂ ↦ s₂.assign j₂ = b₂).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (j₁ | j₂)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hmem
            have hval := congrArg Fin.val hmem
            have hlt := (s₁.assign j₁).isLt
            simp only [concatSchedules] at hval
            omega
          · rintro ⟨_, _, hc⟩
            cases hc
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
          have hbGe : s₁.numBatches ≤ b.1 := not_lt.mp hb
          constructor <;> intro hmem
          · have hval := congrArg Fin.val hmem
            change s₁.numBatches + (s₂.assign j₂).1 = b.1 at hval
            exact Fin.ext (by change (s₂.assign j₂).1 = b.1 - s₁.numBatches; omega)
          · have hval := congrArg Fin.val hmem
            change (s₂.assign j₂).1 = b.1 - s₁.numBatches at hval
            exact Fin.ext (by change s₁.numBatches + (s₂.assign j₂).1 = b.1; omega)
      rw [hset, Finset.card_map, ← BatchSchedule.batchLoad_def]
      exact h₂.2.2 b₂

private lemma concatSchedules_jobStart_inl {ι₁ ι₂ : Type*}
    (s₁ : BatchSchedule ι₁) (s₂ : BatchSchedule ι₂) (j₁ : ι₁) :
    (concatSchedules s₁ s₂).jobStart (Sum.inl j₁) = s₁.jobStart j₁ := by
  have hlt : (s₁.assign j₁).1 < s₁.numBatches := (s₁.assign j₁).isLt
  simp [BatchSchedule.jobStart_apply, concatSchedules, hlt]

private lemma concatSchedules_jobStart_inr {ι₁ ι₂ : Type*}
    (s₁ : BatchSchedule ι₁) (s₂ : BatchSchedule ι₂) (j₂ : ι₂) :
    (concatSchedules s₁ s₂).jobStart (Sum.inr j₂) = s₂.jobStart j₂ := by
  have hnlt : ¬ (s₁.numBatches + (s₂.assign j₂).1 < s₁.numBatches) := by omega
  simp [BatchSchedule.jobStart_apply, concatSchedules, hnlt]

private lemma totalPatientTAT_eq_sum_restrict {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (sample : ι₁ ⊕ ι₂ → LabSample) (δ : ℝ) (sched : BatchSchedule (ι₁ ⊕ ι₂)) :
    totalPatientTAT sample δ sched =
      totalPatientTAT (sample ∘ Sum.inl) δ (restrictLeft sched) +
        totalPatientTAT (sample ∘ Sum.inr) δ (restrictRight sched) := by
  rw [totalPatientTAT_def, totalPatientTAT_def, totalPatientTAT_def, Fintype.sum_sum_type]
  rfl

private lemma maxPatientTAT_eq_max_restrict {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (sample : ι₁ ⊕ ι₂ → LabSample) (δ : ℝ)
    (sched : BatchSchedule (ι₁ ⊕ ι₂)) :
    maxPatientTAT sample δ sched =
      max (maxPatientTAT (sample ∘ Sum.inl) δ (restrictLeft sched))
        (maxPatientTAT (sample ∘ Sum.inr) δ (restrictRight sched)) := by
  refine le_antisymm ?_ ?_
  · rw [maxPatientTAT_le_iff]
    rintro (j₁ | j₂)
    · have hle : schedulePatientTAT (sample ∘ Sum.inl) δ (restrictLeft sched) j₁ ≤
          maxPatientTAT (sample ∘ Sum.inl) δ (restrictLeft sched) :=
        schedulePatientTAT_le_maxPatientTAT _ _ _ j₁
      exact le_trans (by rfl) (le_trans hle (le_max_left _ _))
    · have hle : schedulePatientTAT (sample ∘ Sum.inr) δ (restrictRight sched) j₂ ≤
          maxPatientTAT (sample ∘ Sum.inr) δ (restrictRight sched) :=
        schedulePatientTAT_le_maxPatientTAT _ _ _ j₂
      exact le_trans (by rfl) (le_trans hle (le_max_right _ _))
  · refine max_le ?_ ?_
    · rw [maxPatientTAT_le_iff]
      intro j₁
      exact le_trans (by rfl) (schedulePatientTAT_le_maxPatientTAT sample δ sched (Sum.inl j₁))
    · rw [maxPatientTAT_le_iff]
      intro j₂
      exact le_trans (by rfl) (schedulePatientTAT_le_maxPatientTAT sample δ sched (Sum.inr j₂))

private lemma exists_concatSchedules_of_gap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime)
    {s₁ : BatchSchedule ι₁} {s₂ : BatchSchedule ι₂}
    (hs₁ : IsSampleScheduleFeasible (sample ∘ Sum.inl) spec s₁)
    (hs₂ : IsSampleScheduleFeasible (sample ∘ Sum.inr) spec s₂)
    (hgap : ∀ b₁ : Fin s₁.numBatches, ∀ j₂ : ι₂,
      s₁.start b₁ + spec.cycleTime ≤ (sample (Sum.inr j₂)).arrival) :
    ∃ sched : BatchSchedule (ι₁ ⊕ ι₂),
      IsSampleScheduleFeasible sample spec sched ∧
        (∀ j₁ : ι₁, sched.jobStart (Sum.inl j₁) = s₁.jobStart j₁) ∧
        (∀ j₂ : ι₂, sched.jobStart (Sum.inr j₂) = s₂.jobStart j₂) := by
  classical
  have hs₂' := hs₂
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hs₂'
  have hdisj : ∀ i j : Fin s₂.numBatches, i ≠ j →
      0 < s₂.batchLoad i → 0 < s₂.batchLoad j →
      s₂.start i + spec.cycleTime ≤ s₂.start j ∨
        s₂.start j + spec.cycleTime ≤ s₂.start i := by
    intro i j hij _ _
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hs₂'.1 i j h)
    · exact Or.inr (hs₂'.1 j i h)
  obtain ⟨s₂', hs₂_feas, hpos₂', hjob₂', _⟩ :=
    exists_ordered_nonempty_of_disjoint hδ s₂ hdisj hs₂'.2.1 hs₂'.2.2
  have hbatgap : ∀ b₁ : Fin s₁.numBatches, ∀ b₂ : Fin s₂'.numBatches,
      s₁.start b₁ + spec.cycleTime ≤ s₂'.start b₂ := by
    intro b₁ b₂
    have hcard := hpos₂' b₂
    rw [BatchSchedule.batchLoad_def, Finset.card_pos] at hcard
    obtain ⟨j₂, hj₂⟩ := hcard
    have hj₂eq : s₂'.assign j₂ = b₂ := (Finset.mem_filter.mp hj₂).2
    have harr : (sample (Sum.inr j₂)).arrival ≤ s₂'.jobStart j₂ := hs₂_feas.2.1 j₂
    rw [BatchSchedule.jobStart_apply, hj₂eq] at harr
    exact (hgap b₁ j₂).trans harr
  refine ⟨concatSchedules s₁ s₂', isSampleScheduleFeasible_concatSchedules hs₁ hs₂_feas hbatgap,
    fun j₁ ↦ concatSchedules_jobStart_inl s₁ s₂' j₁,
    fun j₂ ↦ (concatSchedules_jobStart_inr s₁ s₂' j₂).trans (hjob₂' j₂)⟩

/-- Exact multi-day decoupling for total patient TAT (Section 5.4, `L1180–1182`): when
`0 < spec.cycleTime`, if day-1 optimal `s₁` completes its last cycle before day-2 arrivals
(`∀ b₁ j₂, s₁.start b₁ + δ ≤ (sample (Sum.inr j₂)).arrival`) and `s₂` is optimal for day 2,
then there exists a globally optimal schedule over `ι₁ ⊕ ι₂` achieving the sum of the two
daily optima. -/
theorem multiday_sum_decoupling {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime)
    {s₁ : BatchSchedule ι₁} {s₂ : BatchSchedule ι₂}
    (hs₁ : IsSampleScheduleFeasible (sample ∘ Sum.inl) spec s₁)
    (hopt₁ : ∀ t₁ : BatchSchedule ι₁,
      IsSampleScheduleFeasible (sample ∘ Sum.inl) spec t₁ →
        totalPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ ≤
          totalPatientTAT (sample ∘ Sum.inl) spec.cycleTime t₁)
    (hs₂ : IsSampleScheduleFeasible (sample ∘ Sum.inr) spec s₂)
    (hopt₂ : ∀ t₂ : BatchSchedule ι₂,
      IsSampleScheduleFeasible (sample ∘ Sum.inr) spec t₂ →
        totalPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ ≤
          totalPatientTAT (sample ∘ Sum.inr) spec.cycleTime t₂)
    (hgap : ∀ b₁ : Fin s₁.numBatches, ∀ j₂ : ι₂,
      s₁.start b₁ + spec.cycleTime ≤ (sample (Sum.inr j₂)).arrival) :
    ∃ sched : BatchSchedule (ι₁ ⊕ ι₂),
      IsSampleScheduleFeasible sample spec sched ∧
        totalPatientTAT sample spec.cycleTime sched =
          totalPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ +
            totalPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ ∧
        ∀ t : BatchSchedule (ι₁ ⊕ ι₂),
          IsSampleScheduleFeasible sample spec t →
            totalPatientTAT sample spec.cycleTime sched ≤
              totalPatientTAT sample spec.cycleTime t := by
  obtain ⟨sched, hfeas, hj₁, hj₂⟩ := exists_concatSchedules_of_gap hδ hs₁ hs₂ hgap
  have hsum : totalPatientTAT sample spec.cycleTime sched =
      totalPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ +
        totalPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ := by
    rw [totalPatientTAT_def, totalPatientTAT_def, totalPatientTAT_def, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [schedulePatientTAT_apply, scheduleCompletion_apply,
        schedulePatientTAT_apply, scheduleCompletion_apply, hj₁ j₁]
      rfl
    · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [schedulePatientTAT_apply, scheduleCompletion_apply,
        schedulePatientTAT_apply, scheduleCompletion_apply, hj₂ j₂]
      rfl
  refine ⟨sched, hfeas, hsum, fun t ht ↦ ?_⟩
  rw [hsum, totalPatientTAT_eq_sum_restrict]
  exact add_le_add (hopt₁ _ (isSampleScheduleFeasible_restrictLeft ht))
    (hopt₂ _ (isSampleScheduleFeasible_restrictRight ht))

/-- Exact multi-day decoupling for maximum patient TAT (Section 5.4, `L1180–1182`): when
`0 < spec.cycleTime` and both days are nonempty, day-1 minimax optimal `s₁` completing before
day-2 arrivals combines with day-2 minimax optimal `s₂` into a globally minimax optimal schedule
over `ι₁ ⊕ ι₂` whose objective equals `max Opt₁ Opt₂`. -/
theorem multiday_max_decoupling {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂]
    {sample : ι₁ ⊕ ι₂ → LabSample} {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime)
    {s₁ : BatchSchedule ι₁} {s₂ : BatchSchedule ι₂}
    (hs₁ : IsSampleScheduleFeasible (sample ∘ Sum.inl) spec s₁)
    (hopt₁ : ∀ t₁ : BatchSchedule ι₁,
      IsSampleScheduleFeasible (sample ∘ Sum.inl) spec t₁ →
        maxPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ ≤
          maxPatientTAT (sample ∘ Sum.inl) spec.cycleTime t₁)
    (hs₂ : IsSampleScheduleFeasible (sample ∘ Sum.inr) spec s₂)
    (hopt₂ : ∀ t₂ : BatchSchedule ι₂,
      IsSampleScheduleFeasible (sample ∘ Sum.inr) spec t₂ →
        maxPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ ≤
          maxPatientTAT (sample ∘ Sum.inr) spec.cycleTime t₂)
    (hgap : ∀ b₁ : Fin s₁.numBatches, ∀ j₂ : ι₂,
      s₁.start b₁ + spec.cycleTime ≤ (sample (Sum.inr j₂)).arrival) :
    ∃ sched : BatchSchedule (ι₁ ⊕ ι₂),
      IsSampleScheduleFeasible sample spec sched ∧
        maxPatientTAT sample spec.cycleTime sched =
          max (maxPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁)
            (maxPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂) ∧
        ∀ t : BatchSchedule (ι₁ ⊕ ι₂),
          IsSampleScheduleFeasible sample spec t →
            maxPatientTAT sample spec.cycleTime sched ≤
              maxPatientTAT sample spec.cycleTime t := by
  obtain ⟨sched, hfeas, hj₁, hj₂⟩ := exists_concatSchedules_of_gap hδ hs₁ hs₂ hgap
  have hmax : maxPatientTAT sample spec.cycleTime sched =
      max (maxPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁)
        (maxPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂) := by
    refine le_antisymm ?_ ?_
    · rw [maxPatientTAT_le_iff]
      rintro (j₁ | j₂)
      · have hle : schedulePatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ j₁ ≤
            maxPatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ :=
          schedulePatientTAT_le_maxPatientTAT _ _ _ j₁
        have heq : schedulePatientTAT sample spec.cycleTime sched (Sum.inl j₁) =
            schedulePatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ j₁ := by
          rw [schedulePatientTAT_apply, scheduleCompletion_apply,
            schedulePatientTAT_apply, scheduleCompletion_apply, hj₁ j₁]
          rfl
        exact heq ▸ hle.trans (le_max_left _ _)
      · have hle : schedulePatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ j₂ ≤
            maxPatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ :=
          schedulePatientTAT_le_maxPatientTAT _ _ _ j₂
        have heq : schedulePatientTAT sample spec.cycleTime sched (Sum.inr j₂) =
            schedulePatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ j₂ := by
          rw [schedulePatientTAT_apply, scheduleCompletion_apply,
            schedulePatientTAT_apply, scheduleCompletion_apply, hj₂ j₂]
          rfl
        exact heq ▸ hle.trans (le_max_right _ _)
    · refine max_le ?_ ?_
      · rw [maxPatientTAT_le_iff]
        intro j₁
        have heq : schedulePatientTAT (sample ∘ Sum.inl) spec.cycleTime s₁ j₁ =
            schedulePatientTAT sample spec.cycleTime sched (Sum.inl j₁) := by
          rw [schedulePatientTAT_apply, scheduleCompletion_apply,
            schedulePatientTAT_apply, scheduleCompletion_apply, hj₁ j₁]
          rfl
        exact heq ▸ schedulePatientTAT_le_maxPatientTAT sample spec.cycleTime sched (Sum.inl j₁)
      · rw [maxPatientTAT_le_iff]
        intro j₂
        have heq : schedulePatientTAT (sample ∘ Sum.inr) spec.cycleTime s₂ j₂ =
            schedulePatientTAT sample spec.cycleTime sched (Sum.inr j₂) := by
          rw [schedulePatientTAT_apply, scheduleCompletion_apply,
            schedulePatientTAT_apply, scheduleCompletion_apply, hj₂ j₂]
          rfl
        exact heq ▸ schedulePatientTAT_le_maxPatientTAT sample spec.cycleTime sched (Sum.inr j₂)
  refine ⟨sched, hfeas, hmax, fun t ht ↦ ?_⟩
  rw [hmax, maxPatientTAT_eq_max_restrict]
  exact max_le_max (hopt₁ _ (isSampleScheduleFeasible_restrictLeft ht))
    (hopt₂ _ (isSampleScheduleFeasible_restrictRight ht))

/-- Unconditional non-degenerate joint-hypothesis witness for `multiday_sum_decoupling` and
`multiday_max_decoupling` on a 2-day `Fin 2 ⊕ Fin 2` instance under `dxA5000Spec` (`δ = 900` s):
day 1 has two simultaneous vital samples arriving at `t = 600` s (`r = 0, τ = 600, p = 300`,
optimal single-batch start at `600` s, total TAT `3600` s, max TAT `1800` s), and day 2 has two
simultaneous vital samples arriving at `t = 86400 + 600` s (optimal single-batch start at
`87000` s, total TAT `3600` s, max TAT `1800` s), separated by a multi-hour inter-day gap. -/
theorem multiday_decoupling_witness :
    let daySample : Fin 2 ⊕ Fin 2 → LabSample := fun
      | Sum.inl _ =>
        { regTime := 0, transportTime := 600, procTime := 300, priority := .vital, ward := 0 }
      | Sum.inr _ =>
        { regTime := 86400, transportTime := 600, procTime := 300, priority := .vital, ward := 1 }
    ∃ sched : BatchSchedule (Fin 2 ⊕ Fin 2),
      IsSampleScheduleFeasible daySample dxA5000Spec sched ∧
        totalPatientTAT daySample dxA5000Spec.cycleTime sched = 7200 ∧
        maxPatientTAT daySample dxA5000Spec.cycleTime sched = 1800 ∧
        (∀ t : BatchSchedule (Fin 2 ⊕ Fin 2),
          IsSampleScheduleFeasible daySample dxA5000Spec t →
            totalPatientTAT daySample dxA5000Spec.cycleTime sched ≤
              totalPatientTAT daySample dxA5000Spec.cycleTime t ∧
            maxPatientTAT daySample dxA5000Spec.cycleTime sched ≤
              maxPatientTAT daySample dxA5000Spec.cycleTime t) := by
  intro daySample
  let s₁ : BatchSchedule (Fin 2) :=
    { numBatches := 1, start := fun _ ↦ 600, assign := fun _ ↦ 0 }
  let s₂ : BatchSchedule (Fin 2) :=
    { numBatches := 1, start := fun _ ↦ 87000, assign := fun _ ↦ 0 }
  have hs₁ : IsSampleScheduleFeasible (daySample ∘ Sum.inl) dxA5000Spec s₁ := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
      fun j ↦ by simp [s₁, daySample, BatchSchedule.jobStart_apply, LabSample.arrival_apply],
      fun b ↦ by
        rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
        exact (Finset.card_le_univ _).trans (by decide)⟩
  have hs₂ : IsSampleScheduleFeasible (daySample ∘ Sum.inr) dxA5000Spec s₂ := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
      fun j ↦ by
        simp only [s₂, daySample, Function.comp_apply, BatchSchedule.jobStart_apply,
          LabSample.arrival_apply]
        norm_num,
      fun b ↦ by
        rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
        exact (Finset.card_le_univ _).trans (by decide)⟩
  have hsum_fin2 : ∀ f : Fin 2 → ℝ, ∑ i : Fin 2, f i = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum₁ : totalPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime s₁ = 3600 := by
    rw [totalPatientTAT_def, hsum_fin2]
    simp [s₁, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
      scheduleCompletion_apply, BatchSchedule.jobStart_apply]
    norm_num
  have hsum₂ : totalPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime s₂ = 3600 := by
    rw [totalPatientTAT_def, hsum_fin2]
    simp [s₂, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
      scheduleCompletion_apply, BatchSchedule.jobStart_apply]
    norm_num
  have hmax₁ : maxPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime s₁ = 1800 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      simp [s₁, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
    · refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT _ _ s₁ 0)
      simp [s₁, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
  have hmax₂ : maxPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime s₂ = 1800 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      simp [s₂, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
    · refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT _ _ s₂ 0)
      simp [s₂, daySample, dxA5000Spec_cycleTime, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
  have hoptSum₁ : ∀ t₁, IsSampleScheduleFeasible (daySample ∘ Sum.inl) dxA5000Spec t₁ →
      totalPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime s₁ ≤
        totalPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime t₁ := by
    intro t₁ ht₁
    rw [hsum₁, totalPatientTAT_def, hsum_fin2]
    have h0 : 1800 ≤ schedulePatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime t₁ 0 := by
      have h := sample_arrival_add_le_patientTAT ht₁ 0
      have hval : ((daySample ∘ Sum.inl) 0).transportTime + dxA5000Spec.cycleTime +
          ((daySample ∘ Sum.inl) 0).procTime = 1800 := by
        simp [daySample, dxA5000Spec_cycleTime]; norm_num
      linarith
    have h1 : 1800 ≤ schedulePatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime t₁ 1 := by
      have h := sample_arrival_add_le_patientTAT ht₁ 1
      have hval : ((daySample ∘ Sum.inl) 1).transportTime + dxA5000Spec.cycleTime +
          ((daySample ∘ Sum.inl) 1).procTime = 1800 := by
        simp [daySample, dxA5000Spec_cycleTime]; norm_num
      linarith
    linarith
  have hoptSum₂ : ∀ t₂, IsSampleScheduleFeasible (daySample ∘ Sum.inr) dxA5000Spec t₂ →
      totalPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime s₂ ≤
        totalPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime t₂ := by
    intro t₂ ht₂
    rw [hsum₂, totalPatientTAT_def, hsum_fin2]
    have h0 : 1800 ≤ schedulePatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime t₂ 0 := by
      have h := sample_arrival_add_le_patientTAT ht₂ 0
      have hval : ((daySample ∘ Sum.inr) 0).transportTime + dxA5000Spec.cycleTime +
          ((daySample ∘ Sum.inr) 0).procTime = 1800 := by
        simp [daySample, dxA5000Spec_cycleTime]; norm_num
      linarith
    have h1 : 1800 ≤ schedulePatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime t₂ 1 := by
      have h := sample_arrival_add_le_patientTAT ht₂ 1
      have hval : ((daySample ∘ Sum.inr) 1).transportTime + dxA5000Spec.cycleTime +
          ((daySample ∘ Sum.inr) 1).procTime = 1800 := by
        simp [daySample, dxA5000Spec_cycleTime]; norm_num
      linarith
    linarith
  have hoptMax₁ : ∀ t₁, IsSampleScheduleFeasible (daySample ∘ Sum.inl) dxA5000Spec t₁ →
      maxPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime s₁ ≤
        maxPatientTAT (daySample ∘ Sum.inl) dxA5000Spec.cycleTime t₁ := by
    intro t₁ ht₁
    rw [hmax₁]
    have h0 := (sample_arrival_add_le_patientTAT ht₁ 0).trans
      (schedulePatientTAT_le_maxPatientTAT _ _ t₁ 0)
    have hval : ((daySample ∘ Sum.inl) 0).transportTime + dxA5000Spec.cycleTime +
        ((daySample ∘ Sum.inl) 0).procTime = 1800 := by
      simp [daySample, dxA5000Spec_cycleTime]; norm_num
    linarith
  have hoptMax₂ : ∀ t₂, IsSampleScheduleFeasible (daySample ∘ Sum.inr) dxA5000Spec t₂ →
      maxPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime s₂ ≤
        maxPatientTAT (daySample ∘ Sum.inr) dxA5000Spec.cycleTime t₂ := by
    intro t₂ ht₂
    rw [hmax₂]
    have h0 := (sample_arrival_add_le_patientTAT ht₂ 0).trans
      (schedulePatientTAT_le_maxPatientTAT _ _ t₂ 0)
    have hval : ((daySample ∘ Sum.inr) 0).transportTime + dxA5000Spec.cycleTime +
        ((daySample ∘ Sum.inr) 0).procTime = 1800 := by
      simp [daySample, dxA5000Spec_cycleTime]; norm_num
    linarith
  have hgap : ∀ b₁ : Fin s₁.numBatches, ∀ j₂ : Fin 2,
      s₁.start b₁ + dxA5000Spec.cycleTime ≤ (daySample (Sum.inr j₂)).arrival := by
    intro _ _
    simp only [s₁, daySample, dxA5000Spec_cycleTime, LabSample.arrival_apply]
    norm_num
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  obtain ⟨sched, hfeas, hsum, hsumOpt⟩ :=
    multiday_sum_decoupling hδ hs₁ hoptSum₁ hs₂ hoptSum₂ hgap
  obtain ⟨schedM, _, hmaxM, hmaxOptM⟩ :=
    multiday_max_decoupling hδ hs₁ hoptMax₁ hs₂ hoptMax₂ hgap
  have hsum_val : totalPatientTAT daySample dxA5000Spec.cycleTime sched = 7200 := by
    rw [hsum, hsum₁, hsum₂]; norm_num
  have hlb : ∀ k : Fin 2 ⊕ Fin 2,
      1800 ≤ schedulePatientTAT daySample dxA5000Spec.cycleTime sched k := by
    intro k
    have hk := sample_arrival_add_le_patientTAT hfeas k
    have hval : (daySample k).transportTime + dxA5000Spec.cycleTime +
        (daySample k).procTime = 1800 := by
      cases k <;> (simp [daySample, dxA5000Spec_cycleTime]; norm_num)
    linarith
  have hmax_val : maxPatientTAT daySample dxA5000Spec.cycleTime sched = 1800 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      have htot : ∑ k : Fin 2 ⊕ Fin 2,
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched k = 7200 := by
        simpa [totalPatientTAT_def] using hsum_val
      have hsum4 : ∑ k : Fin 2 ⊕ Fin 2,
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched k =
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched (Sum.inl 0) +
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched (Sum.inl 1) +
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched (Sum.inr 0) +
          schedulePatientTAT daySample dxA5000Spec.cycleTime sched (Sum.inr 1) := by
        rw [Fintype.sum_sum_type, hsum_fin2, hsum_fin2]; ring
      have h0 := hlb (Sum.inl 0)
      have h1 := hlb (Sum.inl 1)
      have h2 := hlb (Sum.inr 0)
      have h3 := hlb (Sum.inr 1)
      rcases j with (j₁ | j₂)
      · match j₁ with | 0 => linarith | 1 => linarith
      · match j₂ with | 0 => linarith | 1 => linarith
    · exact (hlb (Sum.inl 0)).trans (schedulePatientTAT_le_maxPatientTAT _ _ sched (Sum.inl 0))
  refine ⟨sched, hfeas, hsum_val, hmax_val, fun t ht ↦ ⟨hsumOpt t ht, ?_⟩⟩
  have hm := hmaxOptM t ht
  rw [hmaxM, hmax₁, hmax₂, max_self] at hm
  linarith

end MultiDayDecoupling

end Papers.arxiv_2512_06820
