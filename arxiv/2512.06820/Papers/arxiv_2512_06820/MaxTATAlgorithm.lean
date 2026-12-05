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

public import PaperLib.Optimization.Scheduling.BatchFeasibility
public import PaperLib.Optimization.Scheduling.ParallelBatch
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2512_06820.Defs
public import Papers.arxiv_2512_06820.OfflineMILP
public import Papers.arxiv_2512_06820.ProblemStatement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Patient TAT Minimization Algorithm and Table 6 Deadlines

Formalization of Appendix A.2 (Algorithm 2 and Equation `(A.9)`) and the Appendix A.3 Table 6
deadline calculations for `arXiv:2512.06820v2`:

- **Deadline construction and equivalence**: initial deadlines `initDeadline`, repaired
  parameterized deadlines `repairedMaxTatDeadline`, exact feasibility reduction
  `isDeadlineFeasible_repairedMaxTatDeadline_iff`, monotonicity in `c`, and upper bound
  `repairedInitUB`.
- **Correctness and complexity of repaired Algorithm 2**: `repairedFindFeasible`,
  `condottaMaxTatOptC`, `condottaMaxTatSearch`, and `condottaMaxTatTotalCondottaSteps`, proving
  `IsSampleScheduleFeasible`, previous-stage completion preservation, `O(|ι|^2 · log₂ UB)`
  worst-case Condotta iteration complexity (`condottaMaxTatTotalCondottaSteps_le`), optimality
  within `1` s in general (`condottaMaxTatSearch_spec`), and exact continuous minimax optimality
  for integer timing parameters (`condottaMaxTatSearch_exact_of_int`).
- **Table 6 (Appendix A.3) verification**: exact match with every Stage-2 and Stage-3
  deadline `d'_j` and Algorithm 2 optimal threshold behavior in Solution 1 and Solution 2
  (`table6_maxTAT_deadlines_verified`).

## Source correspondence

- Appendix A.2, Algorithm 2, Equation `(A.9)` (`main_arxiv.tex` L1495–1597).
- Appendix A.3, Table 6, Figure A.1 (`main_arxiv.tex` L1598–1720).

## Formalization notes

Algorithm 2 (`main_arxiv.tex` L1523–1588) has four statement discrepancies in the printed
pseudocode and derivation (reversed binary-search update branches, missing `+ δ` term in Equation
`(A.9)` and both `d'_j` update loops, clamping previous-stage samples `j ∈ P`, and insufficient
initial upper bound `max_{j ∈ J} (d^{copy}_j - a_j)`). All four are repaired in
`repairedMaxTatDeadline`, `repairedInitUB`, and `condottaMaxTatSearch`, and formalized with
counterexamples in `Papers.«arxiv-2512.06820».MaxTATErrata`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

open Scheduling

/-! ### Initial and parameterized minimax-TAT deadlines -/

section MaxTATDeadlines

variable {ι : Type*}

/-- Initial deadlines `d^{copy}` (Algorithm 2, `L1514–1522`): previous-stage
samples `j ∈ P` receive `C^P_j - p_j`, and remaining samples receive `a_j + 86400`. -/
noncomputable def initDeadline (sample : ι → LabSample) (P : ι → Prop)
    (CP : {j : ι // P j} → ℝ) (j : ι) : ℝ := by
  classical
  exact if h : P j then CP ⟨j, h⟩ - (sample j).procTime
    else (sample j).arrival + secondsPerDay

lemma initDeadline_of_mem {sample : ι → LabSample} {P : ι → Prop}
    {CP : {j : ι // P j} → ℝ} {j : ι} (h : P j) :
    initDeadline sample P CP j = CP ⟨j, h⟩ - (sample j).procTime := by
  classical
  simp [initDeadline, h]

lemma initDeadline_of_not_mem {sample : ι → LabSample} {P : ι → Prop}
    {CP : {j : ι // P j} → ℝ} {j : ι} (h : ¬ P j) :
    initDeadline sample P CP j = (sample j).arrival + secondsPerDay := by
  classical
  simp [initDeadline, h]

/-- Characterization of `initDeadline` feasibility: `sched` is sample-schedule feasible, does not
postpone any sample in `P` beyond `CP`, and processes every remaining sample within 24 hours of
laboratory arrival. -/
theorem isDeadlineFeasible_initDeadline_iff [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ)
    (sched : BatchSchedule ι) :
    IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
        spec.cycleTime spec.capacity sched ↔
      IsSampleScheduleFeasible sample spec sched ∧
        (∀ j : {j : ι // P j}, scheduleCompletion sample spec.cycleTime sched j.1 ≤ CP j) ∧
        (∀ j : ι, ¬ P j → sched.jobEnd spec.cycleTime j ≤ (sample j).arrival + secondsPerDay) := by
  rw [isDeadlineFeasible_iff, isSampleScheduleFeasible_iff]
  constructor
  · rintro ⟨hfeas, hdead⟩
    refine ⟨hfeas, fun ⟨j, hj⟩ ↦ ?_, fun j hj ↦ ?_⟩
    · have hd := hdead j
      rw [initDeadline_of_mem hj, BatchSchedule.jobEnd_apply] at hd
      rw [scheduleCompletion_apply, LabSample.completion_apply]
      linarith
    · have hd := hdead j
      rwa [initDeadline_of_not_mem hj] at hd
  · rintro ⟨hfeas, hP, hrem⟩
    refine ⟨hfeas, fun j ↦ ?_⟩
    by_cases hj : P j
    · rw [initDeadline_of_mem hj, BatchSchedule.jobEnd_apply]
      have hC := hP ⟨j, hj⟩
      rw [scheduleCompletion_apply, LabSample.completion_apply] at hC
      linarith
    · rw [initDeadline_of_not_mem hj]
      exact hrem j hj

/-- Repaired minimax-TAT deadlines for threshold `c` (Algorithm 2, `L1526–1528` with
`+ δ` included and previous-stage samples `P` kept fixed at `C^P_j - p_j`). -/
noncomputable def repairedMaxTatDeadline (sample : ι → LabSample) (spec : CentrifugeSpec)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (c : ℝ) (j : ι) : ℝ := by
  classical
  exact if h : P j then CP ⟨j, h⟩ - (sample j).procTime
    else min ((sample j).arrival + secondsPerDay)
      ((sample j).arrival + spec.cycleTime +
        max 0 (c - (spec.cycleTime + (sample j).procTime + (sample j).transportTime)))

lemma repairedMaxTatDeadline_of_mem {sample : ι → LabSample} {spec : CentrifugeSpec}
    {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {c : ℝ} {j : ι} (h : P j) :
    repairedMaxTatDeadline sample spec P CP c j = CP ⟨j, h⟩ - (sample j).procTime := by
  classical
  simp [repairedMaxTatDeadline, h]

lemma repairedMaxTatDeadline_of_not_mem {sample : ι → LabSample} {spec : CentrifugeSpec}
    {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {c : ℝ} {j : ι} (h : ¬ P j) :
    repairedMaxTatDeadline sample spec P CP c j =
      min ((sample j).arrival + secondsPerDay)
        ((sample j).arrival + spec.cycleTime +
          max 0 (c - (spec.cycleTime + (sample j).procTime + (sample j).transportTime))) := by
  classical
  simp [repairedMaxTatDeadline, h]

/-- Tightening property: `repairedMaxTatDeadline ... c j ≤ initDeadline ... j`. -/
lemma repairedMaxTatDeadline_le_initDeadline (sample : ι → LabSample) (spec : CentrifugeSpec)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (c : ℝ) (j : ι) :
    repairedMaxTatDeadline sample spec P CP c j ≤ initDeadline sample P CP j := by
  by_cases h : P j
  · rw [repairedMaxTatDeadline_of_mem h, initDeadline_of_mem h]
  · rw [repairedMaxTatDeadline_of_not_mem h, initDeadline_of_not_mem h]
    exact min_le_left _ _

/-- Pointwise monotonicity of `repairedMaxTatDeadline` with respect to the threshold `c`. -/
lemma repairedMaxTatDeadline_mono (sample : ι → LabSample) (spec : CentrifugeSpec)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (j : ι) :
    repairedMaxTatDeadline sample spec P CP c₁ j ≤
      repairedMaxTatDeadline sample spec P CP c₂ j := by
  by_cases h : P j
  · rw [repairedMaxTatDeadline_of_mem h, repairedMaxTatDeadline_of_mem h]
  · rw [repairedMaxTatDeadline_of_not_mem h, repairedMaxTatDeadline_of_not_mem h]
    exact min_le_min le_rfl (add_le_add_right (max_le_max le_rfl (sub_le_sub_right hc _)) _)

private lemma max_tat_deadline_algebra (s : LabSample) (δ c start : ℝ) :
    start + δ ≤
        s.arrival + δ + max 0 (c - (δ + s.procTime + s.transportTime)) ↔
      s.patientTAT (s.completion start δ) ≤ max c (δ + s.procTime + s.transportTime) := by
  rw [LabSample.arrival_apply, LabSample.patientTAT_apply, LabSample.completion_apply]
  have hmax : δ + s.procTime + s.transportTime +
      max 0 (c - (δ + s.procTime + s.transportTime)) =
      max c (δ + s.procTime + s.transportTime) := by
    rcases le_total c (δ + s.procTime + s.transportTime) with hle | hle
    · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right hle, add_zero]
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left hle]; ring
  constructor <;> intro h <;> linarith

/-- Exact equivalence for `repairedMaxTatDeadline`: a schedule satisfies
`IsDeadlineFeasible ... (repairedMaxTatDeadline ... c)` if and only if it is sample-schedule
feasible, preserves all previous-stage completions `≤ CP`, meets the 24-hour exit bound for
unscheduled samples, and bounds unscheduled patient TATs by `max c (δ + p_j + τ_j)`. -/
theorem isDeadlineFeasible_repairedMaxTatDeadline_iff [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (c : ℝ)
    (sched : BatchSchedule ι) :
    IsDeadlineFeasible (fun j ↦ (sample j).arrival)
        (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity sched ↔
      IsSampleScheduleFeasible sample spec sched ∧
        (∀ j : {j : ι // P j}, scheduleCompletion sample spec.cycleTime sched j.1 ≤ CP j) ∧
        (∀ j : ι, ¬ P j →
          sched.jobEnd spec.cycleTime j ≤ (sample j).arrival + secondsPerDay ∧
          schedulePatientTAT sample spec.cycleTime sched j ≤
            max c (spec.cycleTime + (sample j).procTime + (sample j).transportTime)) := by
  rw [isDeadlineFeasible_iff, isSampleScheduleFeasible_iff]
  constructor
  · rintro ⟨hfeas, hdead⟩
    refine ⟨hfeas, fun ⟨j, hj⟩ ↦ ?_, fun j hj ↦ ?_⟩
    · have hd := hdead j
      rw [repairedMaxTatDeadline_of_mem hj, BatchSchedule.jobEnd_apply] at hd
      rw [scheduleCompletion_apply, LabSample.completion_apply]
      linarith
    · have hd := hdead j
      rw [repairedMaxTatDeadline_of_not_mem hj, le_min_iff] at hd
      refine ⟨hd.1, ?_⟩
      rw [schedulePatientTAT_apply, scheduleCompletion_apply]
      rw [BatchSchedule.jobEnd_apply] at hd
      exact (max_tat_deadline_algebra (sample j) spec.cycleTime c (sched.jobStart j)).mp hd.2
  · rintro ⟨hfeas, hP, hrem⟩
    refine ⟨hfeas, fun j ↦ ?_⟩
    by_cases hj : P j
    · rw [repairedMaxTatDeadline_of_mem hj, BatchSchedule.jobEnd_apply]
      have hC := hP ⟨j, hj⟩
      rw [scheduleCompletion_apply, LabSample.completion_apply] at hC
      linarith
    · rw [repairedMaxTatDeadline_of_not_mem hj, le_min_iff]
      refine ⟨(hrem j hj).1, ?_⟩
      rw [BatchSchedule.jobEnd_apply]
      exact (max_tat_deadline_algebra (sample j) spec.cycleTime c (sched.jobStart j)).mpr
        (hrem j hj).2

/-- Monotonicity of feasibility in `c` for `repairedMaxTatDeadline`. -/
lemma isDeadlineFeasible_repairedMaxTatDeadline_mono [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) {sched : BatchSchedule ι}
    (h : IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP c₁) spec.cycleTime spec.capacity sched) :
    IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP c₂) spec.cycleTime spec.capacity sched :=
  ⟨h.1, fun j ↦ (h.2 j).trans (repairedMaxTatDeadline_mono sample spec P CP hc j)⟩

/-- Repaired binary-search upper bound: `⌈max_{j ∈ J} (86400 + τ_j + p_j)⌉`, dominating every
unscheduled sample's `TAT_j` whenever `jobEnd j ≤ a_j + 86400`. -/
noncomputable def repairedInitUB [Fintype ι] (sample : ι → LabSample) : ℕ :=
  Finset.univ.sup fun j : ι ↦
    Nat.ceil (secondsPerDay + (sample j).transportTime + (sample j).procTime)

lemma repairedInitUB_eq [Fintype ι] (sample : ι → LabSample) :
    repairedInitUB sample = Finset.univ.sup fun j : ι ↦
      Nat.ceil (secondsPerDay + (sample j).transportTime + (sample j).procTime) := rfl

/-- Each sample's 24-hour exit plus transport and processing time is bounded by
`repairedInitUB`. -/
lemma le_repairedInitUB [Fintype ι] (sample : ι → LabSample) (j : ι) :
    secondsPerDay + (sample j).transportTime + (sample j).procTime ≤
      (repairedInitUB sample : ℝ) := by
  have h1 : secondsPerDay + (sample j).transportTime + (sample j).procTime ≤
      (Nat.ceil (secondsPerDay + (sample j).transportTime + (sample j).procTime) : ℝ) :=
    Nat.le_ceil _
  have h2 : Nat.ceil (secondsPerDay + (sample j).transportTime + (sample j).procTime) ≤
      repairedInitUB sample :=
    Finset.le_sup (f := fun k : ι ↦
      Nat.ceil (secondsPerDay + (sample k).transportTime + (sample k).procTime))
      (Finset.mem_univ j)
  exact h1.trans (by exact_mod_cast h2)

end MaxTATDeadlines

/-! ### Repaired Algorithm 2: binary search + Condotta feasibility, correctness, and runtime -/

section RepairedAlgorithm2

variable {ι : Type*}

/-- Boolean feasibility predicate checked inside Algorithm 2 at threshold `c : ℕ`. -/
noncomputable def repairedFindFeasible [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (c : ℕ) : Bool :=
  (condottaFindFeasible (fun j ↦ (sample j).arrival)
    (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity).isSome

/-- Exact feasibility characterization of `repairedFindFeasible` via Condotta's completeness
theorem when `0 < spec.cycleTime`. -/
lemma repairedFindFeasible_eq_true_iff [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime) {P : ι → Prop}
    {CP : {j : ι // P j} → ℝ} {c : ℕ} :
    repairedFindFeasible sample spec P CP c = true ↔
      ∃ sched : BatchSchedule ι, IsDeadlineFeasible (fun j ↦ (sample j).arrival)
        (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity sched := by
  rw [repairedFindFeasible,
    isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible hδ spec.capacity]

/-- Optimal integer threshold `cOpt ∈ [0, repairedInitUB sample]` computed by Algorithm 2 via
`Scheduling.binarySearchMin`. -/
noncomputable def condottaMaxTatOptC [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) : ℕ :=
  binarySearchMin (repairedFindFeasible sample spec P CP) 0 (repairedInitUB sample)

/-- Final schedule returned by repaired Algorithm 2 (Appendix A.2). -/
noncomputable def condottaMaxTatSearch [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) :
    Option (BatchSchedule ι) :=
  condottaFindFeasible (fun j ↦ (sample j).arrival)
    (repairedMaxTatDeadline sample spec P CP (condottaMaxTatOptC sample spec P CP))
    spec.cycleTime spec.capacity

/-- Number of Condotta feasibility-test iterations executed across a binary search on `[lo, hi]`.
-/
noncomputable def condottaBinarySearchSteps (P : ℕ → Bool) (stepsAt : ℕ → ℕ)
    (lo hi : ℕ) : ℕ :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    stepsAt mid +
      if P mid then condottaBinarySearchSteps P stepsAt lo mid
      else condottaBinarySearchSteps P stepsAt (mid + 1) hi
  else 0
termination_by hi - lo
decreasing_by all_goals omega

private lemma condottaBinarySearchSteps_clog_step {lo hi m : ℕ} (hlt : lo < hi)
    (hm : m ≤ (hi - lo + 2) / 2) :
    1 + Nat.clog 2 m ≤ Nat.clog 2 (hi - lo + 1) := by
  have hmono : Nat.clog 2 m ≤ Nat.clog 2 ((hi - lo + 2) / 2) := Nat.clog_mono_right 2 hm
  have hgt : 1 < hi - lo + 1 := by omega
  have hdiv : (hi - lo + 1 + 2 - 1) / 2 = (hi - lo + 2) / 2 := by
    rw [show hi - lo + 1 + 2 - 1 = hi - lo + 2 by omega]
  have hstep : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 2) / 2) + 1 := by
    rw [Nat.clog_of_one_lt Nat.one_lt_two hgt, hdiv]
  omega

/-- Binary-search Condotta step bound: when every feasibility check costs at most `M`, total
binary-search iterations over `[lo, hi]` are bounded by `Nat.clog 2 (hi - lo + 1) * M`. -/
lemma condottaBinarySearchSteps_le_mul_clog (P : ℕ → Bool) (stepsAt : ℕ → ℕ) {M : ℕ}
    (hM : ∀ c, stepsAt c ≤ M) {lo hi : ℕ} (hle : lo ≤ hi) :
    condottaBinarySearchSteps P stepsAt lo hi ≤ Nat.clog 2 (hi - lo + 1) * M := by
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold condottaBinarySearchSteps
    split_ifs with hlt
    · dsimp only
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte]
        have hrec := ih ((lo + hi) / 2 - lo) (by omega) (lo := lo)
          (hi := (lo + hi) / 2) (by omega) rfl
        have hstep := hM ((lo + hi) / 2)
        have hclog := condottaBinarySearchSteps_clog_step hlt (m := (lo + hi) / 2 - lo + 1)
          (by omega)
        calc
          stepsAt ((lo + hi) / 2) + condottaBinarySearchSteps P stepsAt lo ((lo + hi) / 2)
              ≤ M + Nat.clog 2 ((lo + hi) / 2 - lo + 1) * M := Nat.add_le_add hstep hrec
          _ = (1 + Nat.clog 2 ((lo + hi) / 2 - lo + 1)) * M := by ring
          _ ≤ Nat.clog 2 (hi - lo + 1) * M := Nat.mul_le_mul_right M hclog
          _ = Nat.clog 2 (n + 1) * M := by rw [hdiff]
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (hi - ((lo + hi) / 2 + 1)) (by omega)
          (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) rfl
        have hstep := hM ((lo + hi) / 2)
        have hclog := condottaBinarySearchSteps_clog_step hlt (m := hi - ((lo + hi) / 2 + 1) + 1)
          (by omega)
        calc
          stepsAt ((lo + hi) / 2) +
              condottaBinarySearchSteps P stepsAt ((lo + hi) / 2 + 1) hi
              ≤ M + Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) * M := Nat.add_le_add hstep hrec
          _ = (1 + Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1)) * M := by ring
          _ ≤ Nat.clog 2 (hi - lo + 1) * M := Nat.mul_le_mul_right M hclog
          _ = Nat.clog 2 (n + 1) * M := by rw [hdiff]
    · simp

/-- Total Condotta outer-loop iterations accumulated by `condottaMaxTatSearch`: sum across all
binary-search probes plus the final schedule reconstruction call (`L1590–1591`). -/
noncomputable def condottaMaxTatTotalCondottaSteps [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) : ℕ :=
  condottaBinarySearchSteps (repairedFindFeasible sample spec P CP)
    (fun c ↦ condottaSteps (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity)
    0 (repairedInitUB sample) +
    condottaSteps (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP (condottaMaxTatOptC sample spec P CP))
      spec.cycleTime spec.capacity

/-- Worst-case `O(|ι|^2 · log₂ UB)` Condotta iteration bound (`L1591`):
`condottaMaxTatTotalCondottaSteps ≤ (Nat.clog 2 (repairedInitUB sample + 1) + 1) * |ι|^2`. -/
theorem condottaMaxTatTotalCondottaSteps_le [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (P : ι → Prop) (CP : {j : ι // P j} → ℝ) :
    condottaMaxTatTotalCondottaSteps sample spec P CP ≤
      (Nat.clog 2 (repairedInitUB sample + 1) + 1) * (Fintype.card ι) ^ 2 := by
  have hbs :
      condottaBinarySearchSteps (repairedFindFeasible sample spec P CP)
        (fun c ↦ condottaSteps (fun j ↦ (sample j).arrival)
          (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity)
        0 (repairedInitUB sample) ≤
      Nat.clog 2 (repairedInitUB sample + 1) * (Fintype.card ι) ^ 2 := by
    simpa using condottaBinarySearchSteps_le_mul_clog
      (repairedFindFeasible sample spec P CP)
      (fun c ↦ condottaSteps (fun j ↦ (sample j).arrival)
        (repairedMaxTatDeadline sample spec P CP c) spec.cycleTime spec.capacity)
      (fun c ↦ condottaSteps_le_sq _ _ _ _)
      (Nat.zero_le (repairedInitUB sample))
  have hfinal :
      condottaSteps (fun j ↦ (sample j).arrival)
        (repairedMaxTatDeadline sample spec P CP (condottaMaxTatOptC sample spec P CP))
        spec.cycleTime spec.capacity ≤ (Fintype.card ι) ^ 2 :=
    condottaSteps_le_sq _ _ _ _
  rw [condottaMaxTatTotalCondottaSteps]
  nlinarith

private lemma initDeadline_feasible_imp_repairedInitUB [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {t : BatchSchedule ι}
    (ht : IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
      spec.cycleTime spec.capacity t) :
    IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP (repairedInitUB sample))
      spec.cycleTime spec.capacity t := by
  have ht' := (isDeadlineFeasible_initDeadline_iff sample spec P CP t).mp ht
  rw [isDeadlineFeasible_repairedMaxTatDeadline_iff]
  refine ⟨ht'.1, ht'.2.1, fun j hj ↦ ⟨ht'.2.2 j hj, ?_⟩⟩
  have hbound : schedulePatientTAT sample spec.cycleTime t j ≤
      secondsPerDay + (sample j).transportTime + (sample j).procTime := by
    have hrem := ht'.2.2 j hj
    rw [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply]
    rw [BatchSchedule.jobEnd_apply, LabSample.arrival_apply] at hrem
    linarith
  exact hbound.trans ((le_repairedInitUB sample j).trans (le_max_left _ _))

private lemma repairedFindFeasible_mono [Fintype ι] (sample : ι → LabSample)
    (spec : CentrifugeSpec) (hδ : 0 < spec.cycleTime) (P : ι → Prop)
    (CP : {j : ι // P j} → ℝ) :
    ∀ a b, a ≤ b →
      repairedFindFeasible sample spec P CP a = true →
      repairedFindFeasible sample spec P CP b = true := by
  intro a b hab ha
  rw [repairedFindFeasible_eq_true_iff hδ] at ha ⊢
  rcases ha with ⟨sched, hsched⟩
  exact ⟨sched, isDeadlineFeasible_repairedMaxTatDeadline_mono (by exact_mod_cast hab) hsched⟩

/-- Exactness and within-1-second optimality of repaired Algorithm 2 (Appendix A.2):
whenever at least one `initDeadline`-feasible extension exists with `0 < spec.cycleTime`,
`condottaMaxTatSearch` returns `some sOpt` satisfying:
1. `IsSampleScheduleFeasible sample spec sOpt`;
2. `∀ j : {j // P j}, scheduleCompletion ... sOpt j.1 ≤ CP j` and
   `jobEnd j ≤ a_j + 86400` for `¬ P j`;
3. For every `initDeadline`-feasible `t` and integer `k` bounding `max_{j ∉ P} TAT_j(t) ≤ k`,
   `condottaMaxTatOptC ≤ k` and `∀ j, ¬ P j → TAT_j(sOpt) ≤ k`;
4. If timings on `{j | ¬ P j}` are regular, `TAT_j(sOpt) < max_{k ∉ P} TAT_k(t) + 1`. -/
theorem condottaMaxTatSearch_spec [Fintype ι] {sample : ι → LabSample} {spec : CentrifugeSpec}
    (hδ : 0 < spec.cycleTime) {P : ι → Prop} {CP : {j : ι // P j} → ℝ}
    (hex : ∃ t : BatchSchedule ι, IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (initDeadline sample P CP) spec.cycleTime spec.capacity t) :
    ∃ sOpt : BatchSchedule ι,
      condottaMaxTatSearch sample spec P CP = some sOpt ∧
      IsSampleScheduleFeasible sample spec sOpt ∧
      (∀ j : {j : ι // P j}, scheduleCompletion sample spec.cycleTime sOpt j.1 ≤ CP j) ∧
      (∀ j : ι, ¬ P j →
        sOpt.jobEnd spec.cycleTime j ≤ (sample j).arrival + secondsPerDay ∧
        schedulePatientTAT sample spec.cycleTime sOpt j ≤
          max (condottaMaxTatOptC sample spec P CP : ℝ)
            (spec.cycleTime + (sample j).procTime + (sample j).transportTime)) ∧
      (∀ t : BatchSchedule ι,
        IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
          spec.cycleTime spec.capacity t →
        (∀ k : ℕ, (∀ m : ι, ¬ P m → schedulePatientTAT sample spec.cycleTime t m ≤ (k : ℝ)) →
          condottaMaxTatOptC sample spec P CP ≤ k ∧
            ∀ j : ι, ¬ P j → schedulePatientTAT sample spec.cycleTime sOpt j ≤ (k : ℝ)) ∧
        ((∀ j : ι, ¬ P j → IsSampleTimingRegular (sample j)) →
          ∀ j : ι, ¬ P j → ∃ m : ι, ¬ P m ∧
            (∀ k : ι, ¬ P k →
              schedulePatientTAT sample spec.cycleTime t k ≤
                schedulePatientTAT sample spec.cycleTime t m) ∧
            schedulePatientTAT sample spec.cycleTime sOpt j <
              schedulePatientTAT sample spec.cycleTime t m + 1)) := by
  classical
  rcases hex with ⟨t₀, ht₀⟩
  have hhi : repairedFindFeasible sample spec P CP (repairedInitUB sample) = true := by
    rw [repairedFindFeasible_eq_true_iff hδ]
    exact ⟨t₀, initDeadline_feasible_imp_repairedInitUB ht₀⟩
  have hmin := binarySearchMin_isMin (repairedFindFeasible sample spec P CP)
    (Nat.zero_le (repairedInitUB sample)) hhi
    fun a b _ hab _ ha ↦ repairedFindFeasible_mono sample spec hδ P CP a b hab ha
  have his : (condottaMaxTatSearch sample spec P CP).isSome = true := hmin.2.2.1
  obtain ⟨sOpt, hsOpt⟩ := Option.isSome_iff_exists.mp his
  have hsOpt_dead : IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (repairedMaxTatDeadline sample spec P CP (condottaMaxTatOptC sample spec P CP))
      spec.cycleTime spec.capacity sOpt :=
    condottaFindFeasible_spec hδ hsOpt
  have hsOpt_props := (isDeadlineFeasible_repairedMaxTatDeadline_iff sample spec P CP
    (condottaMaxTatOptC sample spec P CP) sOpt).mp hsOpt_dead
  refine ⟨sOpt, hsOpt, hsOpt_props.1, hsOpt_props.2.1, hsOpt_props.2.2, ?_⟩
  intro t ht
  have hk_bound : ∀ k : ℕ,
      (∀ m : ι, ¬ P m → schedulePatientTAT sample spec.cycleTime t m ≤ (k : ℝ)) →
      condottaMaxTatOptC sample spec P CP ≤ k ∧
        ∀ j : ι, ¬ P j → schedulePatientTAT sample spec.cycleTime sOpt j ≤ (k : ℝ) := by
    intro k hk
    have hfeas_k : IsDeadlineFeasible (fun j ↦ (sample j).arrival)
        (repairedMaxTatDeadline sample spec P CP k) spec.cycleTime spec.capacity t := by
      have ht' := (isDeadlineFeasible_initDeadline_iff sample spec P CP t).mp ht
      rw [isDeadlineFeasible_repairedMaxTatDeadline_iff]
      exact ⟨ht'.1, ht'.2.1, fun j hj ↦ ⟨ht'.2.2 j hj, (hk j hj).trans (le_max_left _ _)⟩⟩
    have htrue_k : repairedFindFeasible sample spec P CP k = true := by
      rw [repairedFindFeasible_eq_true_iff hδ]
      exact ⟨t, hfeas_k⟩
    have hc_le_k : condottaMaxTatOptC sample spec P CP ≤ k := by
      by_contra hgt
      have hk_lt : k < condottaMaxTatOptC sample spec P CP := not_le.mp hgt
      have hfalse := hmin.2.2.2 k (Nat.zero_le k) hk_lt
      rw [htrue_k] at hfalse
      simp at hfalse
    refine ⟨hc_le_k, fun j hj ↦ ?_⟩
    have hlb : spec.cycleTime + (sample j).procTime + (sample j).transportTime ≤
        schedulePatientTAT sample spec.cycleTime t j := by
      have hfeas_t := ((isDeadlineFeasible_initDeadline_iff sample spec P CP t).mp ht).1
      linarith [sample_arrival_add_le_patientTAT hfeas_t j]
    have hmax_le : max (condottaMaxTatOptC sample spec P CP : ℝ)
        (spec.cycleTime + (sample j).procTime + (sample j).transportTime) ≤ (k : ℝ) :=
      max_le (by exact_mod_cast hc_le_k) (hlb.trans (hk j hj))
    exact (hsOpt_props.2.2 j hj).2.trans hmax_le
  refine ⟨hk_bound, fun hreg j hj ↦ ?_⟩
  let S : Finset ι := Finset.univ.filter fun k : ι ↦ ¬ P k
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  let M : ℝ := S.sup' ⟨j, hjS⟩ (schedulePatientTAT sample spec.cycleTime t)
  obtain ⟨m, hmS, hm_eq⟩ := Finset.exists_mem_eq_sup' ⟨j, hjS⟩
    (schedulePatientTAT sample spec.cycleTime t)
  let K : ℕ := Nat.ceil M
  have hM_le : ∀ k : ι, ¬ P k → schedulePatientTAT sample spec.cycleTime t k ≤ (K : ℝ) :=
    fun k hk ↦ (Finset.le_sup' (schedulePatientTAT sample spec.cycleTime t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).trans (Nat.le_ceil M)
  have hK := hk_bound K hM_le
  have ht_feas := ((isDeadlineFeasible_initDeadline_iff sample spec P CP t).mp ht).1
  have hreg_j := hreg j hj
  rw [isSampleTimingRegular_iff] at hreg_j
  have hlb_j : 0 ≤ schedulePatientTAT sample spec.cycleTime t j := by
    have hlb := sample_arrival_add_le_patientTAT ht_feas j
    linarith [hδ, hreg_j.2.1, hreg_j.2.2]
  have hM_nn : 0 ≤ M := hlb_j.trans (Finset.le_sup' _ hjS)
  refine ⟨m, (Finset.mem_filter.mp hmS).2, fun k hk ↦ ?_, ?_⟩
  · exact (Finset.le_sup' (schedulePatientTAT sample spec.cycleTime t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).trans hm_eq.le
  · rw [← hm_eq]
    exact lt_of_le_of_lt (hK.2 j hj) (Nat.ceil_lt_add_one hM_nn)

/-- Exact continuous minimax optimality for integer timings (`L1589`): when all arrival times,
processing times, and `spec.cycleTime` are integers and unscheduled samples are timing-regular,
left-shifting any feasible extension onto `Scheduling.canonicalGrid` yields integer TATs, so
`condottaMaxTatSearch` returns a schedule `sOpt` achieving exact minimum `max_{j ∉ P} TAT_j`
among all feasible `initDeadline` extensions. -/
theorem condottaMaxTatSearch_exact_of_int [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime)
    (hregInt : ∀ j : ι, ∃ z : ℤ, (sample j).regTime = z)
    (htauInt : ∀ j : ι, ∃ z : ℤ, (sample j).transportTime = z)
    (hpInt : ∀ j : ι, ∃ z : ℤ, (sample j).procTime = z)
    (hδInt : ∃ z : ℤ, spec.cycleTime = z)
    {P : ι → Prop} (hreg : ∀ j : ι, ¬ P j → IsSampleTimingRegular (sample j))
    {CP : {j : ι // P j} → ℝ}
    (hex : ∃ t : BatchSchedule ι, IsDeadlineFeasible (fun j ↦ (sample j).arrival)
      (initDeadline sample P CP) spec.cycleTime spec.capacity t) :
    ∃ sOpt : BatchSchedule ι,
      condottaMaxTatSearch sample spec P CP = some sOpt ∧
      IsSampleScheduleFeasible sample spec sOpt ∧
      (∀ j : {j : ι // P j}, scheduleCompletion sample spec.cycleTime sOpt j.1 ≤ CP j) ∧
      ∀ t : BatchSchedule ι,
        IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
          spec.cycleTime spec.capacity t →
        ∀ j : ι, ¬ P j → ∃ m : ι, ¬ P m ∧
          (∀ k : ι, ¬ P k →
            schedulePatientTAT sample spec.cycleTime t k ≤
              schedulePatientTAT sample spec.cycleTime t m) ∧
          schedulePatientTAT sample spec.cycleTime sOpt j ≤
            schedulePatientTAT sample spec.cycleTime t m := by
  classical
  obtain ⟨sOpt, hsOpt, hfeasOpt, hPOpt, _, hspecOpt⟩ := condottaMaxTatSearch_spec hδ hex
  refine ⟨sOpt, hsOpt, hfeasOpt, hPOpt, fun t ht j hj ↦ ?_⟩
  obtain ⟨t', ht', _, ht'_le, ht'_grid⟩ := exists_isDeadlineFeasible_mem_canonicalGrid hδ ht
  let S : Finset ι := Finset.univ.filter fun k : ι ↦ ¬ P k
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  let M' : ℝ := S.sup' ⟨j, hjS⟩ (schedulePatientTAT sample spec.cycleTime t')
  let M : ℝ := S.sup' ⟨j, hjS⟩ (schedulePatientTAT sample spec.cycleTime t)
  obtain ⟨m₀, hm₀S, hm₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨j, hjS⟩
    (schedulePatientTAT sample spec.cycleTime t')
  obtain ⟨m₁, hm₁S, hm₁_eq⟩ := Finset.exists_mem_eq_sup' ⟨j, hjS⟩
    (schedulePatientTAT sample spec.cycleTime t)
  have hm₀_notP : ¬ P m₀ := (Finset.mem_filter.mp hm₀S).2
  have hmem_grid : t'.jobStart m₀ ∈
      canonicalGrid (fun k ↦ (sample k).arrival) spec.cycleTime := by
    rw [BatchSchedule.jobStart_apply]
    exact ht'_grid (t'.assign m₀)
  rcases mem_canonicalGrid_iff.mp hmem_grid with ⟨a₀, k₀, _, ha₀_eq⟩
  obtain ⟨zra, hzr⟩ := hregInt a₀
  obtain ⟨zta, hzt⟩ := htauInt a₀
  obtain ⟨zd, hzd⟩ := hδInt
  obtain ⟨zrm, hzrm⟩ := hregInt m₀
  obtain ⟨zpm, hzpm⟩ := hpInt m₀
  let zM : ℤ := zra + zta + (k₀ : ℤ) * zd + zd + zpm - zrm
  have hM'_int : M' = (zM : ℝ) := by
    dsimp only [M']
    rw [hm₀_eq, schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, ← ha₀_eq, LabSample.arrival_apply]
    push_cast [zM]
    rw [← hzr, ← hzt, ← hzd, ← hzrm, ← hzpm]
  have ht'_feas := ((isDeadlineFeasible_initDeadline_iff sample spec P CP t').mp ht').1
  have hreg_m₀ := hreg m₀ hm₀_notP
  rw [isSampleTimingRegular_iff] at hreg_m₀
  have hm₀_nn : 0 ≤ M' := by
    dsimp only [M']
    rw [hm₀_eq]
    have hlb := sample_arrival_add_le_patientTAT ht'_feas m₀
    linarith [hδ, hreg_m₀.2.1, hreg_m₀.2.2]
  have hzM_nn : 0 ≤ zM := by
    rw [hM'_int] at hm₀_nn
    exact_mod_cast hm₀_nn
  let K : ℕ := zM.toNat
  have hK_eq : (K : ℝ) = M' := by
    rw [hM'_int]
    exact_mod_cast Int.toNat_of_nonneg hzM_nn
  have hM'_le_M : M' ≤ M := by
    refine Finset.sup'_le ⟨j, hjS⟩ _ fun m hm ↦ ?_
    have hpt_le : schedulePatientTAT sample spec.cycleTime t' m ≤
        schedulePatientTAT sample spec.cycleTime t m := by
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply]
      linarith [ht'_le m]
    exact hpt_le.trans (Finset.le_sup' _ hm)
  have ht'_le_K : ∀ m : ι, ¬ P m →
      schedulePatientTAT sample spec.cycleTime t' m ≤ (K : ℝ) := fun m hm ↦ by
    rw [hK_eq]
    exact Finset.le_sup' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
  refine ⟨m₁, (Finset.mem_filter.mp hm₁S).2, fun k hk ↦ ?_, ?_⟩
  · exact (Finset.le_sup' (schedulePatientTAT sample spec.cycleTime t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).trans hm₁_eq.le
  · rw [← hm₁_eq]
    exact ((hspecOpt t' ht').1 K ht'_le_K).2 j hj |>.trans (hK_eq ▸ hM'_le_M)

end RepairedAlgorithm2

/-! ### Table 6 (Appendix A.3) deadline and optimal-threshold verification -/

section Table6MaxTATVerification

/-- Characterizes `condottaMaxTatOptC` as `c0` when `tSol` witnesses feasibility at `c0` and
every `initDeadline`-feasible schedule forces some `j ∉ P` to have `patientTAT ≥ c0`. -/
lemma condottaMaxTatOptC_eq_of_strict_bounds {ι : Type*} [Fintype ι]
    (sample : ι → LabSample)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (tSol : BatchSchedule ι) (c0 : ℕ)
    (hfeas : IsSampleScheduleFeasible sample dxA5000Spec tSol)
    (hP : ∀ j : {j : ι // P j}, scheduleCompletion sample dxA5000Spec.cycleTime tSol j.1 ≤ CP j)
    (hrem : ∀ j : ι, ¬ P j →
      tSol.jobEnd dxA5000Spec.cycleTime j ≤ (sample j).arrival + secondsPerDay ∧
      schedulePatientTAT sample dxA5000Spec.cycleTime tSol j ≤ (c0 : ℝ))
    (hmin_lt : ∀ j : ι, ¬ P j →
      dxA5000Spec.cycleTime + (sample j).procTime + (sample j).transportTime < (c0 : ℝ))
    (hlb : ∀ u : BatchSchedule ι,
      IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
        dxA5000Spec.cycleTime dxA5000Spec.capacity u →
      ∃ j : ι, ¬ P j ∧ (c0 : ℝ) ≤ schedulePatientTAT sample dxA5000Spec.cycleTime u j) :
    condottaMaxTatOptC sample dxA5000Spec P CP = c0 := by
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  have htSol_init : IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
      dxA5000Spec.cycleTime dxA5000Spec.capacity tSol :=
    (isDeadlineFeasible_initDeadline_iff sample dxA5000Spec P CP tSol).mpr
      ⟨hfeas, hP, fun j hj ↦ (hrem j hj).1⟩
  obtain ⟨sOpt, hsOpt, _, _, hsOpt_rem, hspec⟩ := condottaMaxTatSearch_spec hδ ⟨tSol, htSol_init⟩
  have hle : condottaMaxTatOptC sample dxA5000Spec P CP ≤ c0 :=
    ((hspec tSol htSol_init).1 c0 fun m hm ↦ (hrem m hm).2).1
  have hge : c0 ≤ condottaMaxTatOptC sample dxA5000Spec P CP := by
    have hsOpt_dead := condottaFindFeasible_spec hδ hsOpt
    have hsOpt_init : IsDeadlineFeasible (fun j ↦ (sample j).arrival) (initDeadline sample P CP)
        dxA5000Spec.cycleTime dxA5000Spec.capacity sOpt :=
      ⟨hsOpt_dead.1, fun j ↦ (hsOpt_dead.2 j).trans
        (repairedMaxTatDeadline_le_initDeadline _ _ _ _ _ _)⟩
    obtain ⟨j, hj_notP, hj_lb⟩ := hlb sOpt hsOpt_init
    have hj_ub := (hsOpt_rem j hj_notP).2
    have hlt_j := hmin_lt j hj_notP
    by_contra hlt
    have hlt' : (condottaMaxTatOptC sample dxA5000Spec P CP : ℝ) < (c0 : ℝ) := by
      exact_mod_cast (not_le.mp hlt)
    have hmax_lt : max (condottaMaxTatOptC sample dxA5000Spec P CP : ℝ)
        (dxA5000Spec.cycleTime + (sample j).procTime + (sample j).transportTime) < (c0 : ℝ) :=
      max_lt hlt' hlt_j
    linarith
  exact le_antisymm hle hge

/-- Exact verification of Table 6 (Appendix A.3, `main_arxiv.tex` L1599–1629) Stage-2
and Stage-3 `d'_j` deadlines (in seconds) and Algorithm 2 optimal threshold behavior for Solution 1
(`2400` s / `4200` s) and Solution 2 (`2700` s Stage-2 threshold, `0` s Stage-3 threshold hitting
the physical lower bound `3600` s = `60` min for `d'_6 = 3300` s = `55` min). -/
theorem table6_maxTAT_deadlines_verified :
    let sub2 : {j : Fin 6 // isStatimStage table6Sample j} → LabSample := fun j ↦ table6Sample j.1
    let P2 : {j : Fin 6 // isStatimStage table6Sample j} → Prop :=
      fun j ↦ isVitalStage table6Sample j.1
    let CP₁_vit : {j : {j : Fin 6 // isStatimStage table6Sample j} // P2 j} → ℝ := fun j ↦
      scheduleCompletion table6Sample 900 table6Sol1 j.1.1
    let CP₂_vit : {j : {j : Fin 6 // isStatimStage table6Sample j} // P2 j} → ℝ := fun j ↦
      scheduleCompletion table6Sample 900 table6Sol2 j.1.1
    let CP₁_stat : {j : Fin 6 // isStatimStage table6Sample j} → ℝ := fun j ↦
      scheduleCompletion table6Sample 900 table6Sol1 j.1
    let CP₂_stat : {j : Fin 6 // isStatimStage table6Sample j} → ℝ := fun j ↦
      scheduleCompletion table6Sample 900 table6Sol2 j.1
    let s0 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨0, by simp [isStatimStage_iff, table6Sample_eq]⟩
    let s1 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨1, by simp [isStatimStage_iff, table6Sample_eq]⟩
    let s2 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨2, by simp [isStatimStage_iff, table6Sample_eq]⟩
    let s3 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨3, by simp [isStatimStage_iff, table6Sample_eq]⟩
    let s4 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨4, by simp [isStatimStage_iff, table6Sample_eq]⟩
    -- Solution 1 deadlines `d'_1..d'_6 = [17.5, 32.5, 35.0, 50.0, 52.0, 65.0]` min (* 60 s)
    (repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s0 = 1050 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s1 = 1950 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s2 = 2100 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s3 = 3000 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s4 = 3120 ∧
     repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
       CP₁_stat 4200 5 = 3900) ∧
    -- Solution 2 deadlines `d'_1..d'_6 = [25.0, 25.0, 40.0, 55.0, 57.0, 55.0]` min (* 60 s)
    (repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s0 = 1500 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s1 = 1500 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s2 = 2400 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s3 = 3300 ∧
     repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s4 = 3420 ∧
     repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
       CP₂_stat 3600 5 = 3300 ∧
     repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
       CP₂_stat 0 5 = 3300) ∧
    -- Algorithm 2 thresholds and Stage-3 Solution 2 exact optimality
    (condottaMaxTatOptC sub2 dxA5000Spec P2 CP₁_vit = 2400 ∧
     condottaMaxTatOptC table6Sample dxA5000Spec (isStatimStage table6Sample) CP₁_stat = 4200 ∧
     condottaMaxTatOptC sub2 dxA5000Spec P2 CP₂_vit = 2700 ∧
     condottaMaxTatOptC table6Sample dxA5000Spec (isStatimStage table6Sample) CP₂_stat = 0 ∧
     ∃ sOpt₂ : BatchSchedule (Fin 6),
       condottaMaxTatSearch table6Sample dxA5000Spec (isStatimStage table6Sample) CP₂_stat =
         some sOpt₂ ∧
       schedulePatientTAT table6Sample 900 sOpt₂ 5 = 3600) := by
  intro sub2 P2 CP₁_vit CP₂_vit CP₁_stat CP₂_stat s0 s1 s2 s3 s4
  have hs0_mem : P2 s0 := by simp [P2, isVitalStage_iff, s0, table6Sample_eq]
  have hs1_mem : P2 s1 := by simp [P2, isVitalStage_iff, s1, table6Sample_eq]
  have hs2_nmem : ¬ P2 s2 := by simp [P2, isVitalStage_iff, s2, table6Sample_eq]
  have hs3_nmem : ¬ P2 s3 := by simp [P2, isVitalStage_iff, s3, table6Sample_eq]
  have hs4_nmem : ¬ P2 s4 := by simp [P2, isVitalStage_iff, s4, table6Sample_eq]
  have h5_nmem : ¬ isStatimStage table6Sample 5 := by
    simp [isStatimStage_iff, table6Sample_eq]
  have hd1 :
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s0 = 1050 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s1 = 1950 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s2 = 2100 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s3 = 3000 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₁_vit 2400 s4 = 3120 ∧
      repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
        CP₁_stat 4200 5 = 3900 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [repairedMaxTatDeadline_of_mem hs0_mem]
      simp only [CP₁_vit, sub2, s0, scheduleCompletion_apply, LabSample.completion_apply,
        table6Sol1_jobStart_eq, table6Sample_eq]; norm_num
    · rw [repairedMaxTatDeadline_of_mem hs1_mem]
      simp only [CP₁_vit, sub2, s1, scheduleCompletion_apply, LabSample.completion_apply,
        table6Sol1_jobStart_eq, table6Sample_eq]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs2_nmem]
      simp [sub2, s2, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs3_nmem]
      simp [sub2, s3, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs4_nmem]
      simp [sub2, s4, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem h5_nmem]
      simp [table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply, secondsPerDay_def]
      norm_num
  have hd2_3600 : repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
      CP₂_stat 3600 5 = 3300 := by
    rw [repairedMaxTatDeadline_of_not_mem h5_nmem]
    simp [table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply, secondsPerDay_def]
    norm_num
  have hd2_0 : repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
      CP₂_stat 0 5 = 3300 := by
    rw [repairedMaxTatDeadline_of_not_mem h5_nmem]
    simp [table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply, secondsPerDay_def]
    norm_num
  have hd2 :
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s0 = 1500 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s1 = 1500 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s2 = 2400 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s3 = 3300 ∧
      repairedMaxTatDeadline sub2 dxA5000Spec P2 CP₂_vit 2700 s4 = 3420 ∧
      repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
        CP₂_stat 3600 5 = 3300 ∧
      repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample)
        CP₂_stat 0 5 = 3300 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hd2_3600, hd2_0⟩
    · rw [repairedMaxTatDeadline_of_mem hs0_mem]
      simp only [CP₂_vit, sub2, s0, scheduleCompletion_apply, LabSample.completion_apply,
        table6Sol2_jobStart_eq, table6Sample_eq]; norm_num
    · rw [repairedMaxTatDeadline_of_mem hs1_mem]
      simp only [CP₂_vit, sub2, s1, scheduleCompletion_apply, LabSample.completion_apply,
        table6Sol2_jobStart_eq, table6Sample_eq]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs2_nmem]
      simp [sub2, s2, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs3_nmem]
      simp [sub2, s3, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
    · rw [repairedMaxTatDeadline_of_not_mem hs4_nmem]
      simp [sub2, s4, table6Sample_eq, dxA5000Spec_cycleTime, LabSample.arrival_apply,
        secondsPerDay_def]; norm_num
  have hfull := table6Sol1_sol2_feasible
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  have hopt1_vit : condottaMaxTatOptC sub2 dxA5000Spec P2 CP₁_vit = 2400 := by
    refine condottaMaxTatOptC_eq_of_strict_bounds sub2 P2 CP₁_vit
      (restrictFullSchedule table6Sol1) 2400 ?_ ?_ ?_ ?_ ?_
    · exact isSampleScheduleFeasible_restrictFullSchedule hfull.1
    · intro j; exact le_rfl
    · intro ⟨j, hj⟩ hnot
      fin_cases j <;>
        simp [isStatimStage_iff, table6Sample_eq] at hj <;>
        simp [P2, isVitalStage_iff, table6Sample_eq] at hnot <;>
        (simp only [sub2, BatchSchedule.jobEnd_apply, LabSample.arrival_apply, secondsPerDay_def,
          schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
          LabSample.completion_apply, dxA5000Spec_cycleTime, restrictFullSchedule_jobStart,
          table6Sol1_jobStart_eq, table6Sample_eq]; norm_num)
    · intro ⟨j, hj⟩ hnot
      fin_cases j <;>
        simp [isStatimStage_iff, table6Sample_eq] at hj <;>
        simp [P2, isVitalStage_iff, table6Sample_eq] at hnot <;>
        (simp only [sub2, table6Sample_eq, dxA5000Spec_cycleTime]; norm_num)
    · intro u hu
      have hu' := (isDeadlineFeasible_initDeadline_iff sub2 dxA5000Spec P2 CP₁_vit u).mp hu
      have hfeas_u := hu'.1
      rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas_u
      have ha3 : 1920 ≤ u.jobStart s3 := by
        have h3 := hfeas_u.2.1 s3
        simp only [s3, sub2, table6Sample_eq, LabSample.arrival_apply] at h3
        norm_num at h3; exact h3
      have ha4 : 2100 ≤ u.jobStart s4 := by
        have h4 := hfeas_u.2.1 s4
        simp only [s4, sub2, table6Sample_eq, LabSample.arrival_apply] at h4
        norm_num at h4; exact h4
      by_cases hlt3 : u.jobStart s3 < 2100
      · have hne34 : u.assign s3 ≠ u.assign s4 := fun h ↦ by
          have hs : u.jobStart s3 = u.jobStart s4 := by simp [BatchSchedule.jobStart_apply, h]
          linarith
        rcases lt_or_gt_of_ne hne34 with h34 | h43
        · have hs : u.jobStart s3 + 900 ≤ u.jobStart s4 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h34
          refine ⟨s4, hs4_nmem, ?_⟩
          dsimp only [s3, s4] at ha3 hs ⊢
          rw [BatchSchedule.jobStart_apply] at ha3
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply] at hs
          simp only [sub2, schedulePatientTAT_apply, scheduleCompletion_apply,
            LabSample.patientTAT_apply, LabSample.completion_apply, dxA5000Spec_cycleTime,
            table6Sample_eq]
          norm_num; linarith
        · have hs : u.jobStart s4 + 900 ≤ u.jobStart s3 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h43
          refine ⟨s3, hs3_nmem, ?_⟩
          dsimp only [s3, s4] at ha4 hs ⊢
          rw [BatchSchedule.jobStart_apply] at ha4
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply] at hs
          simp only [sub2, schedulePatientTAT_apply, scheduleCompletion_apply,
            LabSample.patientTAT_apply, LabSample.completion_apply, dxA5000Spec_cycleTime,
            table6Sample_eq]
          norm_num; linarith
      · have hge3 : 2100 ≤ u.jobStart s3 := not_lt.mp hlt3
        refine ⟨s3, hs3_nmem, ?_⟩
        dsimp only [s3] at hge3 ⊢
        rw [BatchSchedule.jobStart_apply] at hge3
        simp only [sub2, schedulePatientTAT_apply, scheduleCompletion_apply,
          LabSample.patientTAT_apply, LabSample.completion_apply, dxA5000Spec_cycleTime,
          table6Sample_eq]
        norm_num; linarith
  have hopt1_stat : condottaMaxTatOptC table6Sample dxA5000Spec (isStatimStage table6Sample)
      CP₁_stat = 4200 := by
    refine condottaMaxTatOptC_eq_of_strict_bounds table6Sample (isStatimStage table6Sample)
      CP₁_stat table6Sol1 4200 hfull.1 (fun _ ↦ le_rfl) ?_ ?_ ?_
    · intro j hj
      (fin_cases j <;> simp [isStatimStage_iff, table6Sample_eq] at hj)
      simp only [BatchSchedule.jobEnd_apply, LabSample.arrival_apply, secondsPerDay_def,
        schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, dxA5000Spec_cycleTime, table6Sol1_jobStart_eq,
        table6Sample_eq]
      norm_num
    · intro j hj
      (fin_cases j <;> simp [isStatimStage_iff, table6Sample_eq] at hj)
      simp only [table6Sample_eq, dxA5000Spec_cycleTime]
      norm_num
    · intro u hu
      have hu' := (isDeadlineFeasible_initDeadline_iff table6Sample dxA5000Spec
        (isStatimStage table6Sample) CP₁_stat u).mp hu
      have hfeas_u := hu'.1
      rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas_u
      have h4_le : u.jobStart 4 ≤ 2100 := by
        have h4 := hu'.2.1 s4
        simp only [s4, scheduleCompletion_apply, LabSample.completion_apply, CP₁_stat,
          table6Sol1_jobStart_eq, table6Sample_eq, dxA5000Spec_cycleTime] at h4
        linarith
      have h4_ge : 2100 ≤ u.jobStart 4 := by
        have h4 := hfeas_u.2.1 4
        simp only [table6Sample_eq, LabSample.arrival_apply] at h4
        norm_num at h4; exact h4
      have h5_ge : 2400 ≤ u.jobStart 5 := by
        have h5 := hfeas_u.2.1 5
        simp only [table6Sample_eq, LabSample.arrival_apply] at h5
        norm_num at h5; exact h5
      have hne45 : u.assign 4 ≠ u.assign 5 := fun h ↦ by
        have hs : u.jobStart 4 = u.jobStart 5 := by simp [BatchSchedule.jobStart_apply, h]
        linarith
      have h5_3000 : 3000 ≤ u.jobStart 5 := by
        rcases lt_or_gt_of_ne hne45 with h45 | h54
        · have hs : u.jobStart 4 + 900 ≤ u.jobStart 5 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h45
          linarith
        · have hs : u.jobStart 5 + 900 ≤ u.jobStart 4 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h54
          linarith
      refine ⟨5, h5_nmem, ?_⟩
      rw [BatchSchedule.jobStart_apply] at h5_3000
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, dxA5000Spec_cycleTime, table6Sample_eq]
      norm_num; linarith
  have hopt2_vit : condottaMaxTatOptC sub2 dxA5000Spec P2 CP₂_vit = 2700 := by
    refine condottaMaxTatOptC_eq_of_strict_bounds sub2 P2 CP₂_vit
      (restrictFullSchedule table6Sol2) 2700 ?_ ?_ ?_ ?_ ?_
    · exact isSampleScheduleFeasible_restrictFullSchedule hfull.2
    · intro j; exact le_rfl
    · intro ⟨j, hj⟩ hnot
      fin_cases j <;>
        simp [isStatimStage_iff, table6Sample_eq] at hj <;>
        simp [P2, isVitalStage_iff, table6Sample_eq] at hnot <;>
        (simp only [sub2, BatchSchedule.jobEnd_apply, LabSample.arrival_apply, secondsPerDay_def,
          schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
          LabSample.completion_apply, dxA5000Spec_cycleTime, restrictFullSchedule_jobStart,
          table6Sol2_jobStart_eq, table6Sample_eq]; norm_num)
    · intro ⟨j, hj⟩ hnot
      fin_cases j <;>
        simp [isStatimStage_iff, table6Sample_eq] at hj <;>
        simp [P2, isVitalStage_iff, table6Sample_eq] at hnot <;>
        (simp only [sub2, table6Sample_eq, dxA5000Spec_cycleTime]; norm_num)
    · intro u hu
      have hu' := (isDeadlineFeasible_initDeadline_iff sub2 dxA5000Spec P2 CP₂_vit u).mp hu
      have hfeas_u := hu'.1
      rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas_u
      have hs1_le : u.jobStart s1 ≤ 600 := by
        have h1 := hu'.2.1 ⟨s1, hs1_mem⟩
        simp only [s1, CP₂_vit, sub2, scheduleCompletion_apply, LabSample.completion_apply,
          table6Sol2_jobStart_eq, table6Sample_eq, dxA5000Spec_cycleTime] at h1
        linarith
      have hs1_ge : 600 ≤ u.jobStart s1 := by
        have h1 := hfeas_u.2.1 s1
        simp only [s1, sub2, table6Sample_eq, LabSample.arrival_apply] at h1
        norm_num at h1; exact h1
      have hs2_ge : 1020 ≤ u.jobStart s2 := by
        have h2 := hfeas_u.2.1 s2
        simp only [s2, sub2, table6Sample_eq, LabSample.arrival_apply] at h2
        norm_num at h2; exact h2
      have hne12 : u.assign s1 ≠ u.assign s2 := fun h ↦ by
        have hs : u.jobStart s1 = u.jobStart s2 := by simp [BatchSchedule.jobStart_apply, h]
        linarith
      have hs2_1500 : 1500 ≤ u.jobStart s2 := by
        rcases lt_or_gt_of_ne hne12 with h12 | h21
        · have hs : u.jobStart s1 + 900 ≤ u.jobStart s2 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h12
          linarith
        · have hs : u.jobStart s2 + 900 ≤ u.jobStart s1 := by
            rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
            exact hfeas_u.1 _ _ h21
          linarith
      refine ⟨s2, hs2_nmem, ?_⟩
      dsimp only [s2] at hs2_1500 ⊢
      rw [BatchSchedule.jobStart_apply] at hs2_1500
      simp only [sub2, schedulePatientTAT_apply, scheduleCompletion_apply,
        LabSample.patientTAT_apply, LabSample.completion_apply, dxA5000Spec_cycleTime,
        table6Sample_eq]
      norm_num; linarith
  have hsol2_init : IsDeadlineFeasible (fun j ↦ (table6Sample j).arrival)
      (initDeadline table6Sample (isStatimStage table6Sample) CP₂_stat)
      dxA5000Spec.cycleTime dxA5000Spec.capacity table6Sol2 := by
    rw [isDeadlineFeasible_initDeadline_iff]
    refine ⟨hfull.2, fun _ ↦ le_rfl, fun j hj ↦ ?_⟩
    (fin_cases j <;> simp [isStatimStage_iff, table6Sample_eq] at hj)
    simp only [BatchSchedule.jobEnd_apply, LabSample.arrival_apply, secondsPerDay_def,
      dxA5000Spec_cycleTime, table6Sol2_jobStart_eq, table6Sample_eq]
    norm_num
  obtain ⟨sOpt₂, hsOpt₂, _, _, hsOpt₂_rem, _⟩ :=
    condottaMaxTatSearch_spec hδ ⟨table6Sol2, hsol2_init⟩
  have hsol2_zero_feas : IsDeadlineFeasible (fun j ↦ (table6Sample j).arrival)
      (repairedMaxTatDeadline table6Sample dxA5000Spec (isStatimStage table6Sample) CP₂_stat 0)
      dxA5000Spec.cycleTime dxA5000Spec.capacity table6Sol2 := by
    rw [isDeadlineFeasible_repairedMaxTatDeadline_iff]
    refine ⟨hfull.2, fun _ ↦ le_rfl, fun j hj ↦ ?_⟩
    (fin_cases j <;> simp [isStatimStage_iff, table6Sample_eq] at hj)
    simp only [BatchSchedule.jobEnd_apply, LabSample.arrival_apply, secondsPerDay_def,
      schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, dxA5000Spec_cycleTime, table6Sol2_jobStart_eq,
      table6Sample_eq]
    norm_num
  have htrue0 : repairedFindFeasible table6Sample dxA5000Spec (isStatimStage table6Sample)
      CP₂_stat 0 = true := by
    rw [repairedFindFeasible_eq_true_iff hδ, Nat.cast_zero]
    exact ⟨table6Sol2, hsol2_zero_feas⟩
  have hopt2_stat : condottaMaxTatOptC table6Sample dxA5000Spec
      (isStatimStage table6Sample) CP₂_stat = 0 := by
    have hhi := repairedFindFeasible_mono table6Sample dxA5000Spec hδ
      (isStatimStage table6Sample) CP₂_stat 0 (repairedInitUB table6Sample)
      (Nat.zero_le _) htrue0
    have hmin := binarySearchMin_isMin
      (repairedFindFeasible table6Sample dxA5000Spec (isStatimStage table6Sample) CP₂_stat)
      (Nat.zero_le _) hhi
      fun a b _ hab _ ha ↦ repairedFindFeasible_mono table6Sample dxA5000Spec hδ
        (isStatimStage table6Sample) CP₂_stat a b hab ha
    by_contra hne
    have hpos : 0 < condottaMaxTatOptC table6Sample dxA5000Spec
        (isStatimStage table6Sample) CP₂_stat := Nat.pos_of_ne_zero hne
    have hf0 := hmin.2.2.2 0 le_rfl hpos
    rw [htrue0] at hf0
    simp at hf0
  have hsOpt₂_tat : schedulePatientTAT table6Sample 900 sOpt₂ 5 = 3600 := by
    have hsOpt₂_dead := condottaFindFeasible_spec hδ hsOpt₂
    have hfeasOpt₂ := hsOpt₂_dead.1
    rw [isBatchFeasible_iff] at hfeasOpt₂
    have h5_ge : 2400 ≤ sOpt₂.jobStart 5 := by
      have h5 := hfeasOpt₂.2.1 5
      simp only [table6Sample_eq, LabSample.arrival_apply] at h5
      norm_num at h5; exact h5
    have hlb5 : 3600 ≤ schedulePatientTAT table6Sample 900 sOpt₂ 5 := by
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, table6Sample_eq]
      linarith
    have hub5 : schedulePatientTAT table6Sample 900 sOpt₂ 5 ≤ 3600 := by
      have h := (hsOpt₂_rem 5 h5_nmem).2
      rw [hopt2_stat, Nat.cast_zero, dxA5000Spec_cycleTime] at h
      simp only [table6Sample_eq] at h
      rw [max_eq_right (by norm_num)] at h
      linarith
    linarith
  exact ⟨hd1, hd2, hopt1_vit, hopt1_stat, hopt2_vit, hopt2_stat, sOpt₂, hsOpt₂, hsOpt₂_tat⟩

end Table6MaxTATVerification

end Papers.arxiv_2512_06820
