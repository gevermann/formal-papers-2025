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
public import Papers.arxiv_2512_06820.Defs
public import Papers.arxiv_2512_06820.MaxTATAlgorithm
public import Papers.arxiv_2512_06820.ProblemStatement

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Discrepancy Witnesses for Algorithm 2

Formal counterexamples on `dxA5000Spec` demonstrating the four statement discrepancies in the
printed pseudocode and derivation of Algorithm 2 and Equation `(A.9)` (Appendix A.2,
`main_arxiv.tex` L1501–1591 of `arXiv:2512.06820v2`):

- **Printed literal constructions**: `printedMaxTatDeadline`, `printedClampedMaxTatDeadline`,
  `printedInitUB`, and `printedBinarySearchLoop`.
- **Discrepancy 3 (`alg2_binarySearchDirection_counterexample`)**: reversing `LB ← c + 1` on
  feasible and `UB ← c` on infeasible terminates at an infeasible `c ≤ 43350` on `Fin 2801` (true
  optimum `46200`) and diverges upward to `86400` on `Fin 57` (true optimum `2100`).
- **Discrepancy 4 (`alg2_missingDelta_counterexample`)**: omitting `+ δ` from
  `max 0 (c - (p_j + τ_j))` accepts `c = 1200` on `Fin 57`, returning a schedule whose true
  maximum patient TAT is `≥ 2100`.
- **Discrepancy 5 (`alg2_prevStageClamping_counterexample`)**: clamping over all `j ∈ J` instead of
  `j ∈ J \ P` turns a feasible Stage-2 extension (`c = 1200` on `Fin 114`) infeasible under both
  `withDelta = false` and `withDelta = true`.
- **Discrepancy 6 (`alg2_upperBound_counterexample`)**: initializing
  `UB ← max_{j ∈ J} (d^{copy}_j - a_j)` yields `UB = 86400`, omitting `p_j + τ_j` and rendering
  feasible daily extensions (`TAT = 87600` on `Fin 5377`) unreachable.

## Source correspondence

- Appendix A.2, Algorithm 2, Equation `(A.9)` (`main_arxiv.tex` L1495–1597).

## Formalization notes

All four statements above are witnessed against `repairedMaxTatDeadline`, `repairedInitUB`, and
`condottaMaxTatSearch` from `Papers.«arxiv-2512.06820».MaxTATAlgorithm`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

open Scheduling

/-! ### Printed literal Algorithm 2 constructions -/

section PrintedAlgorithm2

variable {ι : Type*}

/-- Printed literal deadlines (`L1527`, `L1537`, Equation `(A.9)`): omits `+ δ` inside `c - (...)`
when restricting to `j ∉ P`. -/
noncomputable def printedMaxTatDeadline (sample : ι → LabSample) (spec : CentrifugeSpec)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (c : ℝ) (j : ι) : ℝ := by
  classical
  exact if h : P j then CP ⟨j, h⟩ - (sample j).procTime
    else min ((sample j).arrival + secondsPerDay)
      ((sample j).arrival + spec.cycleTime +
        max 0 (c - ((sample j).procTime + (sample j).transportTime)))

lemma printedMaxTatDeadline_of_mem {sample : ι → LabSample} {spec : CentrifugeSpec}
    {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {c : ℝ} {j : ι} (h : P j) :
    printedMaxTatDeadline sample spec P CP c j = CP ⟨j, h⟩ - (sample j).procTime := by
  classical
  simp [printedMaxTatDeadline, h]

lemma printedMaxTatDeadline_of_not_mem {sample : ι → LabSample} {spec : CentrifugeSpec}
    {P : ι → Prop} {CP : {j : ι // P j} → ℝ} {c : ℝ} {j : ι} (h : ¬ P j) :
    printedMaxTatDeadline sample spec P CP c j =
      min ((sample j).arrival + secondsPerDay)
        ((sample j).arrival + spec.cycleTime +
          max 0 (c - ((sample j).procTime + (sample j).transportTime))) := by
  classical
  simp [printedMaxTatDeadline, h]

/-- Printed literal deadline when the `ForEach j ∈ J` loop (`L1526–1528`) also clamps
previous-stage samples `j ∈ P` (`withDelta = true` selects `c - (δ + p + τ)`). -/
noncomputable def printedClampedMaxTatDeadline (sample : ι → LabSample) (spec : CentrifugeSpec)
    (P : ι → Prop) (CP : {j : ι // P j} → ℝ) (withDelta : Bool) (c : ℝ) (j : ι) : ℝ :=
  min (initDeadline sample P CP j)
    ((sample j).arrival + spec.cycleTime +
      max 0 (c - ((if withDelta then spec.cycleTime else 0) +
        (sample j).procTime + (sample j).transportTime)))

/-- Printed binary-search upper bound (`L1523`): `⌈max_{j ∈ J} (d^{copy}_j - a_j)⌉`. -/
noncomputable def printedInitUB [Fintype ι] (sample : ι → LabSample) (P : ι → Prop)
    (CP : {j : ι // P j} → ℝ) : ℕ :=
  Finset.univ.sup fun j : ι ↦
    Nat.ceil (initDeadline sample P CP j - (sample j).arrival)

/-- Literal binary search loop printed in Algorithm 2 (Appendix A.2, `L1524–1534`):
updates `LB ← mid + 1` when feasible and `UB ← mid` (`UB ← c`) when infeasible. -/
def printedBinarySearchLoop (P : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if P mid then printedBinarySearchLoop P (mid + 1) hi
    else printedBinarySearchLoop P lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private lemma printedBinarySearchLoop_le_hi (P : ℕ → Bool) {lo hi : ℕ} (hle : lo ≤ hi) :
    printedBinarySearchLoop P lo hi ≤ hi := by
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold printedBinarySearchLoop
    split_ifs with hlt
    · dsimp only
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte]
        exact ih (hi - ((lo + hi) / 2 + 1)) (by omega)
          (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) rfl
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hih := ih ((lo + hi) / 2 - lo) (by omega) (lo := lo) (hi := (lo + hi) / 2)
          (by omega) rfl
        exact hih.trans (by omega)
    · exact hle

private lemma printedBinarySearchLoop_eq_hi_of_forall_true (P : ℕ → Bool) {lo hi : ℕ}
    (hle : lo ≤ hi) (htrue : ∀ c, lo ≤ c → c < hi → P c = true) :
    printedBinarySearchLoop P lo hi = hi := by
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold printedBinarySearchLoop
    split_ifs with hlt
    · dsimp only
      have hP : P ((lo + hi) / 2) = true := htrue ((lo + hi) / 2) (by omega) (by omega)
      simp only [hP, ↓reduceIte]
      exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) (lo := (lo + hi) / 2 + 1) (hi := hi)
        (by omega) (fun c hc1 hc2 ↦ htrue c (by omega) hc2) rfl
    · omega

end PrintedAlgorithm2

/-! ### Compiled-source statement discrepancy counterexamples for Algorithm 2 (`L1523–1588`) -/

section Algorithm2Errata

private lemma card_le_mul_capacity_of_window {ι : Type*} [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} {sched : BatchSchedule ι}
    (hfeas : IsSampleScheduleFeasible sample spec sched)
    (s : Finset ι) {t₀ : ℝ} {k : ℕ}
    (hlo : ∀ j ∈ s, t₀ ≤ sched.jobStart j)
    (hhi : ∀ j ∈ s, sched.jobEnd spec.cycleTime j < t₀ + ((k + 1 : ℕ) : ℝ) * spec.cycleTime) :
    s.card ≤ k * spec.capacity := by
  classical
  have hfeas' := (isSampleScheduleFeasible_iff sample spec sched).mp hfeas
  let B : Finset (Fin sched.numBatches) :=
    Finset.univ.filter fun b ↦ ∃ j ∈ s, sched.assign j = b
  have hB_le : B.card ≤ k := by
    by_contra hlt
    have hlt' : k < B.card := not_le.mp hlt
    let e : Fin B.card ↪o Fin sched.numBatches := B.orderEmbOfFin rfl
    have hb0 : e ⟨0, Nat.zero_lt_of_lt hlt'⟩ ∈ B := Finset.orderEmbOfFin_mem B rfl _
    have hbk : e ⟨k, hlt'⟩ ∈ B := Finset.orderEmbOfFin_mem B rfl _
    rcases (Finset.mem_filter.mp hb0).2 with ⟨j₀, hj₀s, hj₀b⟩
    rcases (Finset.mem_filter.mp hbk).2 with ⟨jk, hjks, hjkb⟩
    have hstart0 : t₀ ≤ sched.start (e ⟨0, Nat.zero_lt_of_lt hlt'⟩) := by
      rw [← hj₀b, ← BatchSchedule.jobStart_apply]
      exact hlo j₀ hj₀s
    have hsep_ind : ∀ m (hm : m < B.card),
        sched.start (e ⟨0, Nat.zero_lt_of_lt hlt'⟩) + (m : ℝ) * spec.cycleTime ≤
          sched.start (e ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < B.card := Nat.lt_of_succ_lt hm
        have hstep := hfeas'.1 (e ⟨m, hm'⟩) (e ⟨m + 1, hm⟩)
          (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
        have ihm := ih hm'
        rw [Nat.cast_add, Nat.cast_one]
        linarith
    have hk_start := hsep_ind k hlt'
    have hk_end := hhi jk hjks
    rw [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, hjkb] at hk_end
    rw [Nat.cast_add, Nat.cast_one] at hk_end
    linarith
  have hcard_sum : s.card ≤ B.card * spec.capacity := by
    calc
      s.card = ∑ b ∈ B, (s.filter fun j ↦ sched.assign j = b).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, B]
          exact ⟨fun hj ↦ ⟨sched.assign j, ⟨j, hj, rfl⟩, hj, rfl⟩, fun ⟨_, _, hj, _⟩ ↦ hj⟩
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
            hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      _ ≤ ∑ _b ∈ B, spec.capacity := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hsub : s.filter (fun j ↦ sched.assign j = b) ⊆
            Finset.univ.filter fun j ↦ sched.assign j = b :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hload : (Finset.univ.filter fun j ↦ sched.assign j = b).card ≤ spec.capacity := by
          rw [← BatchSchedule.batchLoad_def]; exact hfeas'.2.2 b
        exact (Finset.card_le_card hsub).trans hload
      _ = B.card * spec.capacity := by simp
  exact hcard_sum.trans (Nat.mul_le_mul_right _ hB_le)

private lemma mod_batchLoad_le_56 {M K : ℕ} (hbound : M ≤ 56 * K) (b : Fin K) :
    (Finset.univ.filter fun j : Fin M ↦ (⟨j.1 / 56, by omega⟩ : Fin K) = b).card ≤ 56 := by
  have hinj : Set.InjOn (fun j : Fin M ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
      (Finset.univ.filter fun j : Fin M ↦ (⟨j.1 / 56, by omega⟩ : Fin K) = b) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hq₁ : j₁.1 / 56 = b.1 := congrArg Fin.val (Finset.mem_filter.mp hj₁).2
    have hq₂ : j₂.1 / 56 = b.1 := congrArg Fin.val (Finset.mem_filter.mp hj₂).2
    have hr : j₁.1 % 56 = j₂.1 % 56 := congrArg Fin.val heq
    apply Fin.ext
    omega
  have hle := Finset.card_le_card_of_injOn
    (fun j : Fin M ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
    (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- Discrepancy (3) (Algorithm 2, `L1529–1533`): reversing `LB ← c + 1` and `UB ← c`
causes Algorithm 2 to return an infeasible threshold on feasible instances with optimal `TAT > UB/2`
and to diverge upward to `UB` on small instances:
1. On `Fin 2801` (`50 * 56 + 1` regular samples at `t = 0`, `dxA5000Spec`), repaired Algorithm 2
   finds `condottaMaxTatOptC = 46200` and a feasible schedule with `max TAT = 46200`, whereas the
   printed loop terminates at an infeasible `c ≤ 43350` (`condottaFindFeasible = none`) under both
   `(printedMaxTatDeadline, printedInitUB = 86400)` and
   `(repairedMaxTatDeadline, repairedInitUB = 86700)`.
2. On `Fin 57` (`57` regular samples at `t = 0`, `dxA5000Spec`), minimal `cOpt` is `2100`, whereas
   the printed loop returns `86400`. -/
theorem alg2_binarySearchDirection_counterexample :
    let smp2801 : Fin 2801 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 0, procTime := 300, priority := .statim, ward := 0 }
    let P2801 : Fin 2801 → Prop := fun _ ↦ False
    let CP2801 : {j : Fin 2801 // P2801 j} → ℝ := fun j ↦ False.elim j.2
    let smp57 : Fin 57 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 0, procTime := 300, priority := .statim, ward := 0 }
    let P57 : Fin 57 → Prop := fun _ ↦ False
    let CP57 : {j : Fin 57 // P57 j} → ℝ := fun j ↦ False.elim j.2
    let printedFeas2801 : ℕ → Bool := fun c ↦
      (condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (printedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801 c) 900 56).isSome
    let printedFeas57 : ℕ → Bool := fun c ↦
      (condottaFindFeasible (fun j ↦ (smp57 j).arrival)
        (printedMaxTatDeadline smp57 dxA5000Spec P57 CP57 c) 900 56).isSome
    (∀ j, IsSampleTimingRegular (smp2801 j) ∧ (smp2801 j).arrival < secondsPerDay) ∧
      printedInitUB smp2801 P2801 CP2801 = 86400 ∧
      repairedInitUB smp2801 = 86700 ∧
      condottaMaxTatOptC smp2801 dxA5000Spec P2801 CP2801 = 46200 ∧
      (∃ sOpt, condottaMaxTatSearch smp2801 dxA5000Spec P2801 CP2801 = some sOpt ∧
        maxPatientTAT smp2801 900 sOpt = 46200) ∧
      condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (repairedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801
          (printedBinarySearchLoop (repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801)
            0 (repairedInitUB smp2801))) 900 56 = none ∧
      condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (printedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801
          (printedBinarySearchLoop printedFeas2801
            0 (printedInitUB smp2801 P2801 CP2801))) 900 56 = none ∧
      condottaMaxTatOptC smp57 dxA5000Spec P57 CP57 = 2100 ∧
      printedBinarySearchLoop printedFeas57 0 (printedInitUB smp57 P57 CP57) = 86400 := by
  intro smp2801 P2801 CP2801 smp57 P57 CP57 printedFeas2801 printedFeas57
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  have hreg2801 : ∀ j : Fin 2801,
      IsSampleTimingRegular (smp2801 j) ∧ (smp2801 j).arrival < secondsPerDay := by
    intro j
    simp [smp2801, isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]
  have hpub2801 : printedInitUB smp2801 P2801 CP2801 = 86400 := by
    rw [printedInitUB]
    have hval : ∀ j : Fin 2801,
        Nat.ceil (initDeadline smp2801 P2801 CP2801 j - (smp2801 j).arrival) = 86400 := by
      intro j
      rw [initDeadline_of_not_mem (by simp [P2801] : ¬ P2801 j)]
      simp [secondsPerDay_def]
    simp_rw [hval]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin 2801 ↦ 86400) (Finset.mem_univ (0 : Fin 2801)))
  have hrub2801 : repairedInitUB smp2801 = 86700 := by
    rw [repairedInitUB_eq]
    have hval : ∀ j : Fin 2801,
        Nat.ceil (secondsPerDay + (smp2801 j).transportTime + (smp2801 j).procTime) = 86700 := by
      intro j
      simp only [smp2801, secondsPerDay_def]
      norm_num
    simp_rw [hval]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin 2801 ↦ 86700) (Finset.mem_univ (0 : Fin 2801)))
  let sched2801 : BatchSchedule (Fin 2801) :=
    { numBatches := 51
      start := fun b ↦ (b.1 : ℝ) * 900
      assign := fun j ↦ ⟨j.1 / 56, by omega⟩ }
  have hfeas2801 : IsSampleScheduleFeasible smp2801 dxA5000Spec sched2801 := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hc : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      dsimp only [sched2801]; rw [dxA5000Spec_cycleTime]; linarith
    · simp only [BatchSchedule.jobStart_apply, sched2801, smp2801, LabSample.arrival_apply]
      rw [zero_add]; positivity
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      exact mod_batchLoad_le_56 (by decide) b
  have hinit2801 : IsDeadlineFeasible (fun j ↦ (smp2801 j).arrival)
      (initDeadline smp2801 P2801 CP2801) dxA5000Spec.cycleTime dxA5000Spec.capacity sched2801 := by
    rw [isDeadlineFeasible_initDeadline_iff]
    refine ⟨hfeas2801, fun j ↦ False.elim j.2, fun j _ ↦ ?_⟩
    simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched2801, smp2801,
      LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime]
    have hdiv : ((j.1 / 56 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast (by omega : j.1 / 56 ≤ 50)
    linarith
  have h2801_win : ∀ (u : BatchSchedule (Fin 2801)),
      IsSampleScheduleFeasible smp2801 dxA5000Spec u →
      (∀ j : Fin 2801, u.jobEnd 900 j < 45900) → False := by
    intro u hu hub
    have hcard := card_le_mul_capacity_of_window hu Finset.univ (t₀ := 0) (k := 50)
      (fun j _ ↦ by
        have hr := ((isSampleScheduleFeasible_iff _ _ _).mp hu).2.1 j
        simpa [smp2801, LabSample.arrival_apply] using hr)
      (fun j _ ↦ by
        rw [dxA5000Spec_cycleTime]
        have hj := hub j; norm_num at hj ⊢; exact hj)
    simp only [Finset.card_univ, Fintype.card_fin, dxA5000Spec_capacity] at hcard
    omega
  have hopt2801 : condottaMaxTatOptC smp2801 dxA5000Spec P2801 CP2801 = 46200 := by
    refine condottaMaxTatOptC_eq_of_strict_bounds smp2801 P2801 CP2801 sched2801 46200
      hfeas2801 (fun j ↦ False.elim j.2) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun u hu ↦ ?_)
    · simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched2801, smp2801,
        LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime,
        schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply]
      have hdiv : ((j.1 / 56 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast (by omega : j.1 / 56 ≤ 50)
      exact ⟨by linarith, by linarith⟩
    · simp [smp2801, dxA5000Spec_cycleTime]; norm_num
    · have hu' := ((isDeadlineFeasible_initDeadline_iff smp2801 dxA5000Spec P2801 CP2801 u).mp hu).1
      by_contra hlt
      push Not at hlt
      refine h2801_win u hu' fun j ↦ ?_
      have hj := hlt j (by simp [P2801])
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, BatchSchedule.jobEnd_apply, smp2801,
        dxA5000Spec_cycleTime] at hj ⊢
      push_cast at hj
      linarith
  obtain ⟨sOpt2801, hsOpt2801, hfeas_s2801, _, hs_rem, _⟩ :=
    condottaMaxTatSearch_spec hδ ⟨sched2801, hinit2801⟩
  have hmax2801 : maxPatientTAT smp2801 900 sOpt2801 = 46200 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      have h := (hs_rem j (by simp [P2801])).2
      rw [hopt2801] at h
      simp only [dxA5000Spec_cycleTime, smp2801] at h
      rw [max_eq_left (by norm_num)] at h
      exact h
    · by_contra hlt
      have hlt' : maxPatientTAT smp2801 900 sOpt2801 < 46200 := not_le.mp hlt
      refine h2801_win sOpt2801 hfeas_s2801 fun j ↦ ?_
      have hj := (schedulePatientTAT_le_maxPatientTAT smp2801 900 sOpt2801 j).trans_lt hlt'
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, BatchSchedule.jobEnd_apply, smp2801] at hj ⊢
      linarith
  have hrep_43350_false :
      repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801 43350 = false := by
    by_contra htrue
    have htrue' : repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801 43350 = true :=
      Bool.eq_true_of_not_eq_false htrue
    rw [repairedFindFeasible_eq_true_iff hδ] at htrue'
    rcases htrue' with ⟨u, hu⟩
    have hu' := (isDeadlineFeasible_repairedMaxTatDeadline_iff _ _ _ _ _ _).mp hu
    exact h2801_win u hu'.1 fun j ↦ by
      have hj := (hu'.2.2 j (by simp [P2801])).2
      simp only [dxA5000Spec_cycleTime, smp2801, schedulePatientTAT_apply,
        scheduleCompletion_apply, LabSample.patientTAT_apply, LabSample.completion_apply,
        BatchSchedule.jobEnd_apply] at hj ⊢
      rw [max_eq_left (by norm_num)] at hj
      rw [BatchSchedule.jobStart_apply] at hj ⊢
      push_cast at hj
      linarith
  have hrep_loop_none :
      condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (repairedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801
          (printedBinarySearchLoop (repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801)
            0 (repairedInitUB smp2801))) 900 56 = none := by
    rw [hrub2801]
    have hstep1 : printedBinarySearchLoop
        (repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801) 0 86700 ≤ 43350 := by
      conv_lhs => unfold printedBinarySearchLoop
      simp only [show (0 : ℕ) < 86700 by decide, ↓reduceDIte,
        show (0 + 86700) / 2 = 43350 by decide, hrep_43350_false, Bool.false_eq_true, ↓reduceIte]
      exact printedBinarySearchLoop_le_hi _ (Nat.zero_le 43350)
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    have hu' := (isDeadlineFeasible_repairedMaxTatDeadline_iff smp2801 dxA5000Spec P2801 CP2801
      _ u).mp hdead
    have hc_le : (printedBinarySearchLoop
        (repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801) 0 86700 : ℝ) ≤ 43350 := by
      exact_mod_cast hstep1
    exact h2801_win u hu'.1 fun j ↦ by
      have hj := (hu'.2.2 j (by simp [P2801])).2
      simp only [dxA5000Spec_cycleTime, smp2801, schedulePatientTAT_apply,
        scheduleCompletion_apply, LabSample.patientTAT_apply, LabSample.completion_apply,
        BatchSchedule.jobEnd_apply] at hj ⊢
      have hm : max ((printedBinarySearchLoop
          (repairedFindFeasible smp2801 dxA5000Spec P2801 CP2801) 0 86700 : ℕ) : ℝ)
          (900 + 300 + 0) ≤ 43350 := max_le hc_le (by norm_num)
      rw [BatchSchedule.jobStart_apply] at hj ⊢
      linarith
  have hpr_43200_false : printedFeas2801 43200 = false := by
    by_contra htrue
    have htrue' : (condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (printedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801 43200) 900 56).isSome = true :=
      Bool.eq_true_of_not_eq_false htrue
    rw [isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible
      (by norm_num : (0 : ℝ) < 900) 56] at htrue'
    rcases htrue' with ⟨u, hu⟩
    refine h2801_win u ((isSampleScheduleFeasible_iff _ _ _).mpr hu.1) fun j ↦ ?_
    have hj := hu.2 j
    rw [printedMaxTatDeadline_of_not_mem (by simp [P2801])] at hj
    simp only [smp2801, LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime] at hj
    have hmin : min (0 + 0 + 86400 : ℝ) (0 + 0 + 900 + max 0 (43200 - (300 + 0))) = 43800 := by
      norm_num
    rw [hmin] at hj
    linarith
  have hpr_loop_none :
      condottaFindFeasible (fun j ↦ (smp2801 j).arrival)
        (printedMaxTatDeadline smp2801 dxA5000Spec P2801 CP2801
          (printedBinarySearchLoop printedFeas2801
            0 (printedInitUB smp2801 P2801 CP2801))) 900 56 = none := by
    rw [hpub2801]
    have hstep1 : printedBinarySearchLoop printedFeas2801 0 86400 ≤ 43200 := by
      conv_lhs => unfold printedBinarySearchLoop
      simp only [show (0 : ℕ) < 86400 by decide, ↓reduceDIte,
        show (0 + 86400) / 2 = 43200 by decide, hpr_43200_false, Bool.false_eq_true, ↓reduceIte]
      exact printedBinarySearchLoop_le_hi _ (Nat.zero_le 43200)
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    refine h2801_win u ((isSampleScheduleFeasible_iff _ _ _).mpr hdead.1) fun j ↦ ?_
    have hj := hdead.2 j
    rw [printedMaxTatDeadline_of_not_mem (by simp [P2801])] at hj
    simp only [smp2801, LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime] at hj
    have hc_le : (printedBinarySearchLoop printedFeas2801 0 86400 : ℝ) ≤ 43200 := by
      exact_mod_cast hstep1
    have hle_rhs : min ((0 : ℝ) + 0 + 86400)
        (0 + 0 + 900 + max 0 ((printedBinarySearchLoop printedFeas2801 0 86400 : ℝ) -
          (300 + 0))) ≤ 43800 :=
      (min_le_right _ _).trans (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 42900) (by linarith :
        (printedBinarySearchLoop printedFeas2801 0 86400 : ℝ) - (300 + 0) ≤ 42900)])
    linarith
  let sched57 : BatchSchedule (Fin 57) :=
    { numBatches := 2
      start := fun b ↦ if b = 0 then 0 else 900
      assign := fun j ↦ ⟨j.1 / 56, by omega⟩ }
  have hfeas57 : IsSampleScheduleFeasible smp57 dxA5000Spec sched57 := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hi2 : i.1 < 2 := i.2
      have hj2 : j.1 < 2 := j.2
      have h1 : (1 : Fin sched57.numBatches).1 = 1 := rfl
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hj1 : j = 1 := Fin.ext (by rw [h1]; omega)
      subst hi0; subst hj1
      dsimp only [sched57]; rw [dxA5000Spec_cycleTime]; norm_num
    · simp only [BatchSchedule.jobStart_apply, sched57, smp57, LabSample.arrival_apply]
      split_ifs <;> norm_num
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      exact mod_batchLoad_le_56 (by decide) b
  have h57_win : ∀ (u : BatchSchedule (Fin 57)),
      IsSampleScheduleFeasible smp57 dxA5000Spec u →
      (∀ j : Fin 57, u.jobEnd 900 j < 1800) → False := by
    intro u hu hub
    have hcard := card_le_mul_capacity_of_window hu Finset.univ (t₀ := 0) (k := 1)
      (fun j _ ↦ by
        have hr := ((isSampleScheduleFeasible_iff _ _ _).mp hu).2.1 j
        simpa [smp57, LabSample.arrival_apply] using hr)
      (fun j _ ↦ by
        rw [dxA5000Spec_cycleTime]
        have hj := hub j; norm_num at hj ⊢; exact hj)
    simp only [Finset.card_univ, Fintype.card_fin, dxA5000Spec_capacity] at hcard
    omega
  have hopt57 : condottaMaxTatOptC smp57 dxA5000Spec P57 CP57 = 2100 := by
    refine condottaMaxTatOptC_eq_of_strict_bounds smp57 P57 CP57 sched57 2100
      hfeas57 (fun j ↦ False.elim j.2) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun u hu ↦ ?_)
    · simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched57, smp57,
        LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime,
        schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    · simp [smp57, dxA5000Spec_cycleTime]; norm_num
    · have hu' := ((isDeadlineFeasible_initDeadline_iff smp57 dxA5000Spec P57 CP57 u).mp hu).1
      by_contra hlt
      push Not at hlt
      refine h57_win u hu' fun j ↦ ?_
      have hj := hlt j (by simp [P57])
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, BatchSchedule.jobEnd_apply, smp57,
        dxA5000Spec_cycleTime] at hj ⊢
      push_cast at hj
      linarith
  have hpub57 : printedInitUB smp57 P57 CP57 = 86400 := by
    rw [printedInitUB]
    have hval : ∀ j : Fin 57,
        Nat.ceil (initDeadline smp57 P57 CP57 j - (smp57 j).arrival) = 86400 := fun j ↦ by
      rw [initDeadline_of_not_mem (by simp [P57] : ¬ P57 j)]; simp [secondsPerDay_def]
    simp_rw [hval]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin 57 ↦ 86400) (Finset.mem_univ (0 : Fin 57)))
  have hpr57_ge : ∀ c : ℕ, 1200 ≤ c → printedFeas57 c = true := fun c hc ↦ by
    change (condottaFindFeasible (fun j ↦ (smp57 j).arrival)
      (printedMaxTatDeadline smp57 dxA5000Spec P57 CP57 c) 900 56).isSome = true
    rw [isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible (by norm_num : (0 : ℝ) < 900) 56]
    refine ⟨sched57, (isSampleScheduleFeasible_iff _ _ _).mp hfeas57, fun j ↦ ?_⟩
    rw [printedMaxTatDeadline_of_not_mem (by simp [P57]), le_min_iff]
    simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched57, smp57,
      LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime]
    have hc' : (1200 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    split_ifs <;>
      exact ⟨by norm_num, by linarith [le_max_right (0 : ℝ) ((c : ℝ) - (300 + 0))]⟩
  have hpr57_loop : printedBinarySearchLoop printedFeas57 0 (printedInitUB smp57 P57 CP57) =
      86400 := by
    rw [hpub57]
    conv_lhs => unfold printedBinarySearchLoop
    have h43200 : printedFeas57 43200 = true := hpr57_ge 43200 (by decide)
    simp only [show (0 : ℕ) < 86400 by decide, ↓reduceDIte,
      show (0 + 86400) / 2 = 43200 by decide, h43200, ↓reduceIte]
    exact printedBinarySearchLoop_eq_hi_of_forall_true _ (by decide) fun c hc1 _ ↦
      hpr57_ge c (by omega)
  exact ⟨hreg2801, hpub2801, hrub2801, hopt2801, ⟨sOpt2801, hsOpt2801, hmax2801⟩,
    hrep_loop_none, hpr_loop_none, hopt57, hpr57_loop⟩

/-- Discrepancy (4) (Algorithm 2, `L1527`, `L1537`, Equation `(A.9)` `L1552`, and `L1571–1588`):
omitting `+ δ` inside `max{0, c - (δ + p_j + τ_j)}` accepts `c = 1200` on a `Fin 57` instance
whose true minimal maximum patient TAT is `2100` (`> 1200`), violating `TAT_j ≤ c` (`L1587`). -/
theorem alg2_missingDelta_counterexample :
    let smp : Fin 57 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 0, procTime := 300, priority := .statim, ward := 0 }
    let P : Fin 57 → Prop := fun _ ↦ False
    let CP : {j : Fin 57 // P j} → ℝ := fun j ↦ False.elim j.2
    (∀ j, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay) ∧
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (repairedMaxTatDeadline smp dxA5000Spec P CP 1200) 900 56 = none ∧
      ∃ sched : BatchSchedule (Fin 57),
        condottaFindFeasible (fun j ↦ (smp j).arrival)
          (printedMaxTatDeadline smp dxA5000Spec P CP 1200) 900 56 = some sched ∧
        IsSampleScheduleFeasible smp dxA5000Spec sched ∧
        1200 < maxPatientTAT smp 900 sched ∧
        2100 ≤ maxPatientTAT smp 900 sched := by
  intro smp P CP
  have hreg : ∀ j : Fin 57, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay :=
    fun j ↦ by simp [smp, isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]
  have hwin : ∀ u : BatchSchedule (Fin 57), IsSampleScheduleFeasible smp dxA5000Spec u →
      (∀ j : Fin 57, u.jobEnd 900 j < 1800) → False := by
    intro u hu hub
    have hcard := card_le_mul_capacity_of_window hu Finset.univ (t₀ := 0) (k := 1)
      (fun j _ ↦ by
        have hr := ((isSampleScheduleFeasible_iff _ _ _).mp hu).2.1 j
        simpa [smp, LabSample.arrival_apply] using hr)
      (fun j _ ↦ by
        rw [dxA5000Spec_cycleTime]
        have hj := hub j; norm_num at hj ⊢; exact hj)
    simp only [Finset.card_univ, Fintype.card_fin, dxA5000Spec_capacity] at hcard
    omega
  have hrep_none : condottaFindFeasible (fun j ↦ (smp j).arrival)
      (repairedMaxTatDeadline smp dxA5000Spec P CP 1200) 900 56 = none := by
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    have hu' := (isDeadlineFeasible_repairedMaxTatDeadline_iff smp dxA5000Spec P CP 1200 u).mp
      hdead
    refine hwin u hu'.1 fun j ↦ ?_
    have hj := (hu'.2.2 j (by simp [P])).2
    simp only [dxA5000Spec_cycleTime, smp, schedulePatientTAT_apply, scheduleCompletion_apply,
      LabSample.patientTAT_apply, LabSample.completion_apply, BatchSchedule.jobEnd_apply] at hj ⊢
    rw [max_eq_left (by norm_num)] at hj
    rw [BatchSchedule.jobStart_apply] at hj ⊢
    linarith
  let sched₂ : BatchSchedule (Fin 57) :=
    { numBatches := 2
      start := fun b ↦ if b = 0 then 0 else 900
      assign := fun j ↦ ⟨j.1 / 56, by omega⟩ }
  have hfeas₂ : IsSampleScheduleFeasible smp dxA5000Spec sched₂ := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hi2 : i.1 < 2 := i.2
      have hj2 : j.1 < 2 := j.2
      have h1 : (1 : Fin sched₂.numBatches).1 = 1 := rfl
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hj1 : j = 1 := Fin.ext (by rw [h1]; omega)
      subst hi0; subst hj1
      dsimp only [sched₂]; rw [dxA5000Spec_cycleTime]; norm_num
    · simp only [BatchSchedule.jobStart_apply, sched₂, smp, LabSample.arrival_apply]
      split_ifs <;> norm_num
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      exact mod_batchLoad_le_56 (by decide) b
  have hpr_feas : ∃ u : BatchSchedule (Fin 57),
      IsDeadlineFeasible (fun j ↦ (smp j).arrival)
        (printedMaxTatDeadline smp dxA5000Spec P CP 1200) 900 56 u := by
    refine ⟨sched₂, (isSampleScheduleFeasible_iff _ _ _).mp hfeas₂, fun j ↦ ?_⟩
    rw [printedMaxTatDeadline_of_not_mem (by simp [P])]
    simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched₂, smp,
      LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime]
    split_ifs <;> norm_num
  have his : (condottaFindFeasible (fun j ↦ (smp j).arrival)
      (printedMaxTatDeadline smp dxA5000Spec P CP 1200) 900 56).isSome :=
    (isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible
      (by norm_num : (0 : ℝ) < 900) 56).mpr hpr_feas
  obtain ⟨sched, hsched⟩ := Option.isSome_iff_exists.mp his
  have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hsched
  have hfeas_sched : IsSampleScheduleFeasible smp dxA5000Spec sched :=
    (isSampleScheduleFeasible_iff _ _ _).mpr hdead.1
  have htat_ge : 2100 ≤ maxPatientTAT smp 900 sched := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    refine hwin sched hfeas_sched fun j ↦ ?_
    have hj := (schedulePatientTAT_le_maxPatientTAT smp 900 sched j).trans_lt hlt'
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, BatchSchedule.jobEnd_apply, smp] at hj ⊢
    linarith
  exact ⟨hreg, hrep_none, sched, hsched, hfeas_sched, by linarith, htat_ge⟩

/-- Discrepancy (5) (Algorithm 2, `L1526–1528`, `L1536–1538`): updating `d'_j` over all
`j ∈ J` instead of restricting to `j ∈ J \ P` clamps already scheduled previous-stage samples `P`,
rendering feasible Stage-2 extensions (`c = 1200` on `113` vitals + `1` statim) strictly
infeasible under both `withDelta = false` and `withDelta = true`. -/
theorem alg2_prevStageClamping_counterexample :
    let smp : Fin 114 → LabSample := fun j ↦
      if j.1 < 113 then
        { regTime := 0, transportTime := 0, procTime := 300, priority := .vital, ward := 0 }
      else
        { regTime := 1800, transportTime := 0, procTime := 300, priority := .statim, ward := 0 }
    let P : Fin 114 → Prop := fun j ↦ j.1 < 113
    let CP : {j : Fin 114 // P j} → ℝ := fun j ↦
      ((j.1.1 / 56 + 1 : ℕ) : ℝ) * 900 + 300
    (∀ j, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay) ∧
      (∃ sOpt,
        condottaMaxTatSearch smp dxA5000Spec P CP = some sOpt ∧
        condottaMaxTatOptC smp dxA5000Spec P CP ≤ 1200 ∧
        schedulePatientTAT smp 900 sOpt ⟨113, by decide⟩ ≤ 1200) ∧
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (printedClampedMaxTatDeadline smp dxA5000Spec P CP false 1200) 900 56 = none ∧
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (printedClampedMaxTatDeadline smp dxA5000Spec P CP true 1200) 900 56 = none := by
  intro smp P CP
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  have hreg : ∀ j : Fin 114, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay := by
    intro j
    dsimp only [smp]
    split_ifs
    · simp [isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]
    · simp [isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]; norm_num
  let sched114 : BatchSchedule (Fin 114) :=
    { numBatches := 3
      start := fun b ↦ (b.1 : ℝ) * 900
      assign := fun j ↦ if hj : j.1 < 113 then ⟨j.1 / 56, by omega⟩ else ⟨2, by decide⟩ }
  have hfeas114 : IsSampleScheduleFeasible smp dxA5000Spec sched114 := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hc : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      dsimp only [sched114]; rw [dxA5000Spec_cycleTime]; linarith
    · dsimp only [BatchSchedule.jobStart_apply, sched114, smp]
      split_ifs with h1 <;> simp only [LabSample.arrival_apply]
      · rw [zero_add]; positivity
      · have hj113 : j.1 = 113 := by omega
        norm_num
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      have hinj : Set.InjOn (fun j : Fin 114 ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
          (Finset.univ.filter fun j : Fin 114 ↦ sched114.assign j = b) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 := congrArg Fin.val (Finset.mem_filter.mp hj₁).2
        have h2 := congrArg Fin.val (Finset.mem_filter.mp hj₂).2
        have hr : j₁.1 % 56 = j₂.1 % 56 := congrArg Fin.val heq
        dsimp only [sched114] at h1 h2
        split_ifs at h1 h2 with c1 c2 <;> simp only at h1 h2
        · apply Fin.ext; omega
        · have hj113 : j₂.1 = 113 := by omega
          omega
        · have hj113 : j₁.1 = 113 := by omega
          omega
        · apply Fin.ext; omega
      simpa using Finset.card_le_card_of_injOn
        (fun j : Fin 114 ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
        (fun _ _ ↦ Finset.mem_univ _) hinj
  have hinit114 : IsDeadlineFeasible (fun j ↦ (smp j).arrival)
      (initDeadline smp P CP) dxA5000Spec.cycleTime dxA5000Spec.capacity sched114 := by
    rw [isDeadlineFeasible_initDeadline_iff]
    refine ⟨hfeas114, fun ⟨j, hj⟩ ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [P] at hj
      simp only [scheduleCompletion_apply, LabSample.completion_apply, BatchSchedule.jobStart_apply,
        sched114, smp, CP, hj, ↓reduceDIte, ↓reduceIte, dxA5000Spec_cycleTime]
      push_cast; ring_nf; exact le_rfl
    · dsimp only [P] at hj
      have hj113 : j.1 = 113 := by omega
      simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched114, smp,
        LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime, hj, ↓reduceDIte,
        ↓reduceIte]
      norm_num
  obtain ⟨sOpt, hsOpt, _, _, _, hspec⟩ := condottaMaxTatSearch_spec hδ ⟨sched114, hinit114⟩
  have h1200_le : ∀ m : Fin 114, ¬ P m → schedulePatientTAT smp 900 sched114 m ≤ (1200 : ℝ) := by
    intro m hm
    dsimp only [P] at hm
    have hm113 : m.1 = 113 := by omega
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, BatchSchedule.jobStart_apply, sched114, smp, hm, ↓reduceDIte,
      ↓reduceIte]
    norm_num
  have hspec1200 := (hspec sched114 hinit114).1 1200 h1200_le
  have hclamped_none : ∀ wd : Bool,
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (printedClampedMaxTatDeadline smp dxA5000Spec P CP wd 1200) 900 56 = none := by
    intro wd
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    let vitals : Finset (Fin 114) := Finset.univ.filter P
    have hv_card : vitals.card = 113 := by
      have hinj : vitals = (Finset.univ : Finset (Fin 113)).map
          ⟨fun k : Fin 113 ↦ (⟨k.1, by omega⟩ : Fin 114),
            fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 114)) h)⟩ := by
        ext j
        simp only [vitals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, P]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
      rw [hinj, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hfeas_u : IsSampleScheduleFeasible smp dxA5000Spec u := by
      rw [isSampleScheduleFeasible_iff, dxA5000Spec_cycleTime, dxA5000Spec_capacity]
      exact hdead.1
    have hwin := card_le_mul_capacity_of_window hfeas_u vitals (t₀ := 0) (k := 2)
      (fun j hj ↦ by
        have hp : j.1 < 113 := (Finset.mem_filter.mp hj).2
        have hr := hdead.1.2.1 j
        simpa [smp, hp, LabSample.arrival_apply] using hr)
      (fun j hj ↦ by
        have hp : j.1 < 113 := (Finset.mem_filter.mp hj).2
        have hd := hdead.2 j
        rw [dxA5000Spec_cycleTime]
        rw [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply] at hd
        have hrhs : printedClampedMaxTatDeadline smp dxA5000Spec P CP wd 1200 j ≤ 1800 := by
          dsimp only [printedClampedMaxTatDeadline]
          refine (min_le_right _ _).trans ?_
          simp only [smp, hp, ↓reduceIte, LabSample.arrival_apply, dxA5000Spec_cycleTime]
          cases wd <;> norm_num
        norm_num
        linarith)
    rw [hv_card, dxA5000Spec_capacity] at hwin
    omega
  exact ⟨hreg, ⟨sOpt, hsOpt, hspec1200.1, hspec1200.2 ⟨113, by decide⟩ (by simp [P])⟩,
    hclamped_none false, hclamped_none true⟩

/-- Discrepancy (6) (Algorithm 2, `L1523`): initializing
`UB ← max_{j ∈ J} (d^{copy}_j - a_j)` gives `UB = 86400` even when a sample in `J \ P` is
physically delayed beyond `86400` after a full day of previous-stage batches (`5376 = 96 * 56`
vitals in `[0, 86400]` plus `1` statim at `τ = 1200`), rendering `c = printedInitUB = 86400`
strictly infeasible while `repairedInitUB = 87900` finds the optimal schedule (`TAT = 87600`). -/
theorem alg2_upperBound_counterexample :
    let smp : Fin 5377 → LabSample := fun j ↦
      if j.1 < 5376 then
        { regTime := 0, transportTime := 0, procTime := 300, priority := .vital, ward := 0 }
      else
        { regTime := 0, transportTime := 1200, procTime := 300, priority := .statim, ward := 0 }
    let P : Fin 5377 → Prop := fun j ↦ j.1 < 5376
    let CP : {j : Fin 5377 // P j} → ℝ := fun j ↦
      ((j.1.1 / 56 + 1 : ℕ) : ℝ) * 900 + 300
    (∀ j, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay) ∧
      printedInitUB smp P CP = 86400 ∧
      repairedInitUB smp = 87900 ∧
      (∃ sOpt,
        condottaMaxTatSearch smp dxA5000Spec P CP = some sOpt ∧
        schedulePatientTAT smp 900 sOpt ⟨5376, by decide⟩ = 87600) ∧
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (repairedMaxTatDeadline smp dxA5000Spec P CP (printedInitUB smp P CP)) 900 56 = none ∧
      condottaFindFeasible (fun j ↦ (smp j).arrival)
        (printedMaxTatDeadline smp dxA5000Spec P CP (printedInitUB smp P CP)) 900 56 = none := by
  intro smp P CP
  have hδ : 0 < dxA5000Spec.cycleTime := isCentrifugeSpecRegular_dxA5000Spec.2
  have hreg : ∀ j : Fin 5377, IsSampleTimingRegular (smp j) ∧ (smp j).arrival < secondsPerDay := by
    intro j
    dsimp only [smp]
    split_ifs
    · simp [isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]
    · simp [isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def]; norm_num
  have hpub : printedInitUB smp P CP = 86400 := by
    rw [printedInitUB]
    apply le_antisymm
    · refine Finset.sup_le fun j _ ↦ ?_
      by_cases hj : P j
      · rw [initDeadline_of_mem hj]
        dsimp only [P] at hj
        simp only [smp, hj, ↓reduceIte, LabSample.arrival_apply, CP]
        refine Nat.ceil_le.mpr ?_
        have hdiv : ((j.1 / 56 : ℕ) : ℝ) + 1 ≤ 96 := by
          exact_mod_cast (by omega : j.1 / 56 + 1 ≤ 96)
        push_cast
        linarith
      · rw [initDeadline_of_not_mem hj]
        simp [secondsPerDay_def]
    · have h5376 := Finset.le_sup (f := fun j : Fin 5377 ↦
        Nat.ceil (initDeadline smp P CP j - (smp j).arrival)) (Finset.mem_univ ⟨5376, by decide⟩)
      rw [initDeadline_of_not_mem (by simp [P] : ¬ P ⟨5376, by decide⟩)] at h5376
      simpa [secondsPerDay_def] using h5376
  have hrub : repairedInitUB smp = 87900 := by
    rw [repairedInitUB_eq]
    apply le_antisymm
    · refine Finset.sup_le fun j _ ↦ ?_
      dsimp only [smp]
      split_ifs <;> simp only [secondsPerDay_def] <;>
        exact Nat.ceil_le.mpr (by norm_num)
    · have h5376 := Finset.le_sup (f := fun j : Fin 5377 ↦
        Nat.ceil (secondsPerDay + (smp j).transportTime + (smp j).procTime))
        (Finset.mem_univ ⟨5376, by decide⟩)
      have h5376_eq : secondsPerDay + (smp ⟨5376, by decide⟩).transportTime +
          (smp ⟨5376, by decide⟩).procTime = ((87900 : ℕ) : ℝ) := by
        simp only [smp, show ¬ (5376 : ℕ) < 5376 by decide, ↓reduceIte, secondsPerDay_def]
        norm_num
      rw [h5376_eq, Nat.ceil_natCast] at h5376
      exact h5376
  let sched5377 : BatchSchedule (Fin 5377) :=
    { numBatches := 97
      start := fun b ↦ (b.1 : ℝ) * 900
      assign := fun j ↦ if hj : j.1 < 5376 then ⟨j.1 / 56, by omega⟩ else ⟨96, by decide⟩ }
  have hfeas5377 : IsSampleScheduleFeasible smp dxA5000Spec sched5377 := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hc : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      dsimp only [sched5377]; rw [dxA5000Spec_cycleTime]; linarith
    · dsimp only [BatchSchedule.jobStart_apply, sched5377, smp]
      split_ifs with h1 <;> simp only [LabSample.arrival_apply]
      · rw [zero_add]; positivity
      · have hj5376 : j.1 = 5376 := by omega
        norm_num
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      have hinj : Set.InjOn (fun j : Fin 5377 ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
          (Finset.univ.filter fun j : Fin 5377 ↦ sched5377.assign j = b) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 := congrArg Fin.val (Finset.mem_filter.mp hj₁).2
        have h2 := congrArg Fin.val (Finset.mem_filter.mp hj₂).2
        have hr : j₁.1 % 56 = j₂.1 % 56 := congrArg Fin.val heq
        dsimp only [sched5377] at h1 h2
        split_ifs at h1 h2 with c1 c2 <;> simp only at h1 h2
        · apply Fin.ext; omega
        · omega
        · omega
        · apply Fin.ext; omega
      simpa using Finset.card_le_card_of_injOn
        (fun j : Fin 5377 ↦ (⟨j.1 % 56, Nat.mod_lt _ (by decide)⟩ : Fin 56))
        (fun _ _ ↦ Finset.mem_univ _) hinj
  have hinit5377 : IsDeadlineFeasible (fun j ↦ (smp j).arrival)
      (initDeadline smp P CP) dxA5000Spec.cycleTime dxA5000Spec.capacity sched5377 := by
    rw [isDeadlineFeasible_initDeadline_iff]
    refine ⟨hfeas5377, fun ⟨j, hj⟩ ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [P] at hj
      simp only [scheduleCompletion_apply, LabSample.completion_apply, BatchSchedule.jobStart_apply,
        sched5377, smp, CP, hj, ↓reduceDIte, ↓reduceIte, dxA5000Spec_cycleTime]
      push_cast; ring_nf; exact le_rfl
    · dsimp only [P] at hj
      have hj5376 : j.1 = 5376 := by omega
      simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, sched5377, smp,
        LabSample.arrival_apply, secondsPerDay_def, dxA5000Spec_cycleTime, hj, ↓reduceDIte,
        ↓reduceIte]
      norm_num
  obtain ⟨sOpt, hsOpt, hfeasOpt, hPOpt, _, hspecOpt⟩ :=
    condottaMaxTatSearch_spec hδ ⟨sched5377, hinit5377⟩
  have h87600_le : ∀ m : Fin 5377, ¬ P m →
      schedulePatientTAT smp 900 sched5377 m ≤ (87600 : ℝ) := by
    intro m hm
    dsimp only [P] at hm
    have hm5376 : m.1 = 5376 := by omega
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, BatchSchedule.jobStart_apply, sched5377, smp, hm, ↓reduceDIte,
      ↓reduceIte]
    norm_num
  have hwin : ∀ u : BatchSchedule (Fin 5377), IsSampleScheduleFeasible smp dxA5000Spec u →
      (∀ j : Fin 5377, u.jobEnd 900 j < 87300) → False := by
    intro u hu hub
    have hcard := card_le_mul_capacity_of_window hu Finset.univ (t₀ := 0) (k := 96)
      (fun j _ ↦ by
        have hr := ((isSampleScheduleFeasible_iff _ _ _).mp hu).2.1 j
        dsimp only [smp, LabSample.arrival_apply] at hr
        split_ifs at hr <;> linarith)
      (fun j _ ↦ by
        rw [dxA5000Spec_cycleTime]
        have hj := hub j; norm_num at hj ⊢; exact hj)
    simp only [Finset.card_univ, Fintype.card_fin, dxA5000Spec_capacity] at hcard
    omega
  have htat_opt : schedulePatientTAT smp 900 sOpt ⟨5376, by decide⟩ = 87600 := by
    apply le_antisymm
    · exact (hspecOpt sched5377 hinit5377).1 87600 h87600_le |>.2 ⟨5376, by decide⟩ (by simp [P])
    · by_contra hlt
      have hlt' := not_le.mp hlt
      refine hwin sOpt hfeasOpt fun j ↦ ?_
      by_cases hj : P j
      · dsimp only [P] at hj
        have hC := hPOpt ⟨j, hj⟩
        simp only [scheduleCompletion_apply, LabSample.completion_apply, CP, smp, hj, ↓reduceIte,
          dxA5000Spec_cycleTime, BatchSchedule.jobEnd_apply] at hC ⊢
        have hdiv : ((j.1 / 56 + 1 : ℕ) : ℝ) ≤ 96 := by
          exact_mod_cast (by omega : j.1 / 56 + 1 ≤ 96)
        linarith
      · dsimp only [P] at hj
        have hjv : j.1 = 5376 := by omega
        have hj5376 : j = ⟨5376, by decide⟩ := Fin.ext hjv
        subst hj5376
        simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
          LabSample.completion_apply, BatchSchedule.jobEnd_apply, smp, hj, ↓reduceIte] at hlt' ⊢
        linarith
  have hrep_none : condottaFindFeasible (fun j ↦ (smp j).arrival)
      (repairedMaxTatDeadline smp dxA5000Spec P CP (printedInitUB smp P CP)) 900 56 = none := by
    rw [hpub]
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    refine hwin u ((isSampleScheduleFeasible_iff _ _ _).mpr hdead.1) fun j ↦ ?_
    have hj_d := hdead.2 j
    by_cases hj : P j
    · rw [repairedMaxTatDeadline_of_mem hj] at hj_d
      dsimp only [P] at hj
      simp only [smp, hj, ↓reduceIte, CP] at hj_d
      have hdiv : ((j.1 / 56 + 1 : ℕ) : ℝ) ≤ 96 := by
        exact_mod_cast (by omega : j.1 / 56 + 1 ≤ 96)
      linarith
    · rw [repairedMaxTatDeadline_of_not_mem hj] at hj_d
      dsimp only [P] at hj
      simp only [smp, hj, ↓reduceIte, LabSample.arrival_apply, secondsPerDay_def,
        dxA5000Spec_cycleTime] at hj_d
      rw [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply]
      norm_num at hj_d
      linarith [hj_d]
  have hpr_none : condottaFindFeasible (fun j ↦ (smp j).arrival)
      (printedMaxTatDeadline smp dxA5000Spec P CP (printedInitUB smp P CP)) 900 56 = none := by
    rw [hpub]
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hdead := condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 900) hu
    refine hwin u ((isSampleScheduleFeasible_iff _ _ _).mpr hdead.1) fun j ↦ ?_
    have hj_d := hdead.2 j
    by_cases hj : P j
    · rw [printedMaxTatDeadline_of_mem hj] at hj_d
      dsimp only [P] at hj
      simp only [smp, hj, ↓reduceIte, CP] at hj_d
      have hdiv : ((j.1 / 56 + 1 : ℕ) : ℝ) ≤ 96 := by
        exact_mod_cast (by omega : j.1 / 56 + 1 ≤ 96)
      linarith
    · rw [printedMaxTatDeadline_of_not_mem hj] at hj_d
      dsimp only [P] at hj
      simp only [smp, hj, ↓reduceIte, LabSample.arrival_apply, secondsPerDay_def,
        dxA5000Spec_cycleTime] at hj_d
      rw [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply]
      norm_num at hj_d
      linarith [hj_d]
  exact ⟨hreg, hpub, hrub, ⟨sOpt, hsOpt, htat_opt⟩, hrep_none, hpr_none⟩

end Algorithm2Errata

end Papers.arxiv_2512_06820
