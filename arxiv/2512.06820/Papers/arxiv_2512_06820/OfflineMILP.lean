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
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2512_06820.Defs
public import Papers.arxiv_2512_06820.ProblemStatement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline Perfect-Knowledge MILP, Hierarchical Algorithm, and Table 6 Witnesses

Formalization of Section 4.5 (Algorithm 1), Appendix A.1 (Equations `(A.1)–(A.8)`), and
Appendix A.3 (Table 6, Figure A.1) of `arXiv:2512.06820v2`:

- **Offline batching MILP `(A.1)–(A.8)`**: `offlineMILPObjective`, `IsOfflineMILPFeasible` (built
  directly on `Scheduling.SatisfiesBatchMILP`), bidirectional schedule equivalence with
  `IsSampleScheduleFeasible` at batch bound `B = Fintype.card ι`
  (`IsOfflineMILPFeasible.toSampleSchedule`, `IsSampleScheduleFeasible.toOfflineMILPVars`), and
  exact objective reduction to `totalPatientTAT`.
- **Appendix A.1 batch-count bound discrepancies (`L1476–1479`)**: `printedMaxBatches`, proving
  both strict infeasibility on `Fin 5377` (`offlineMILP_batchBound_infeasible`) and strict
  suboptimality by at least `898` s on `Fin 97` (`offlineMILP_batchBound_suboptimal`) under
  `dxA5000Spec` for `B = min |J| ⌊86400 / δ⌋ = 96` vs. the repaired bound `B = |J|`.
- **Three-stage hierarchical optimization schema (Algorithm 1)**:
  `IsHierarchicalExtensionFeasible`, `IsFrozenExtensionFeasible`, equivalence between
  completion-freezing (`L1494`) and upper-bound constraints under `totalPatientTAT` optimality
  (`isFrozenExtensionFeasible_iff_of_minTotalTAT`), sorted batch start-time extraction
  (`extractBatchStarts`), stage-optimality predicates (`IsStage1Optimal`, `IsStage2Optimal`,
  `IsStage3Optimal`), and exactness of multi-solution three-stage search
  (`hierarchical_three_stage_exactness`).
- **Appendix A.3 numerical example (Table 6, Figure A.1)**:
  complete verification of `table6Sample` (`Fin 6`), global `vital` optimality of both
  `table6Sol1` and `table6Sol2` (`3600` s = `60` min) with MILP certificates, conditional and
  global `statim`/`routine` minimax optimality (`2400`/`4200` s vs. `2700`/`3600` s), and
  global lexicographic optimality (`table6Sol1_lexicographically_optimal`).

## Source correspondence

- Section 4.5, Algorithm 1 (`main_arxiv.tex` L889–954).
- Appendix A.1, Equations `(A.1)–(A.8)` (`main_arxiv.tex` L1447–1494).
- Appendix A.3, Table 6, Figure A.1 (`main_arxiv.tex` L1598–1720).

## Formalization notes

- Appendix A.1 (`main_arxiv.tex` L1476–1479) sets `|\mathcal{B}| = min{|J|, ⌊86400 / δ⌋}`,
  rendering daily instances with `> 96 * N` samples infeasible and `97`-batch daily instances
  suboptimal; the repaired bound is `B = |J|` (`BatchSchedule.numBatches_le_card_of_pos`).
- Appendix A.1 (`(A.3)`, L1467) writes `S^B_{b-1} + δ ≤ S^B_b` cleanly over `Fin B`; no
  other MILP formulation discrepancies appear once `B = |J|`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

open Scheduling

/-! ### Offline batching MILP `(A.1)–(A.8)` and exact `BatchSchedule` equivalence -/

section OfflineMILPModel

variable {ι : Type*}

/-- Objective `(A.1)` (`L1464`) of the offline perfect-knowledge batching MILP: sum of
sample completion times `∑ j, v.C j`. -/
def offlineMILPObjective [Fintype ι] {B : ℕ} (v : OfflineMILPVars ι B) : ℝ :=
  ∑ j : ι, v.C j

lemma offlineMILPObjective_def [Fintype ι] {B : ℕ} (v : OfflineMILPVars ι B) :
    offlineMILPObjective v = ∑ j : ι, v.C j := rfl

/-- Feasibility of offline MILP variables `v : OfflineMILPVars ι B` for `(A.2)–(A.8)`
(`L1466–1474`), formulated directly via `Scheduling.SatisfiesBatchMILP`. -/
def IsOfflineMILPFeasible [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (M : ℝ) {B : ℕ} (v : OfflineMILPVars ι B) : Prop :=
  SatisfiesBatchMILP (fun j ↦ (sample j).arrival) (fun j ↦ (sample j).procTime)
    spec.cycleTime M spec.capacity B v.y v.C v.S

lemma isOfflineMILPFeasible_def [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (M : ℝ) {B : ℕ} (v : OfflineMILPVars ι B) :
    IsOfflineMILPFeasible sample spec M v =
      SatisfiesBatchMILP (fun j ↦ (sample j).arrival) (fun j ↦ (sample j).procTime)
        spec.cycleTime M spec.capacity B v.y v.C v.S := rfl

@[simp, grind =]
lemma isOfflineMILPFeasible_iff [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (M : ℝ) {B : ℕ} (v : OfflineMILPVars ι B) :
    IsOfflineMILPFeasible sample spec M v ↔
      SatisfiesBatchMILP (fun j ↦ (sample j).arrival) (fun j ↦ (sample j).procTime)
        spec.cycleTime M spec.capacity B v.y v.C v.S := Iff.rfl

/-- Printed batch-count bound `min(|ι|, ⌊86400 / δ⌋)` from Appendix A.1 (`L1476–1479`). -/
noncomputable def printedMaxBatches (ι : Type*) [Fintype ι] (spec : CentrifugeSpec) : ℕ :=
  min (Fintype.card ι) (Nat.floor (secondsPerDay / spec.cycleTime))

lemma printedMaxBatches_def (ι : Type*) [Fintype ι] (spec : CentrifugeSpec) :
    printedMaxBatches ι spec =
      min (Fintype.card ι) (Nat.floor (secondsPerDay / spec.cycleTime)) := rfl

/-- Reindexes `OfflineMILPVars ι B₁` along a batch-count equality `h : B₁ = B₂`. -/
def OfflineMILPVars.cast {B₁ B₂ : ℕ} (h : B₁ = B₂) (v : OfflineMILPVars ι B₁) :
    OfflineMILPVars ι B₂ where
  y := fun j b ↦ v.y j (Fin.cast h.symm b)
  C := v.C
  S := fun b ↦ v.S (Fin.cast h.symm b)

lemma offlineMILPObjective_cast [Fintype ι] {B₁ B₂ : ℕ} (h : B₁ = B₂)
    (v : OfflineMILPVars ι B₁) :
    offlineMILPObjective (v.cast h) = offlineMILPObjective v := rfl

lemma isOfflineMILPFeasible_cast [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (M : ℝ) {B₁ B₂ : ℕ} (h : B₁ = B₂) (v : OfflineMILPVars ι B₁) :
    IsOfflineMILPFeasible sample spec M (v.cast h) ↔ IsOfflineMILPFeasible sample spec M v := by
  subst h; rfl

/-- Backward MILP extraction: any `IsOfflineMILPFeasible` solution with `0 ≤ spec.cycleTime`
induces a feasible `BatchSchedule ι` with identical completion times and total patient TAT equal to
`offlineMILPObjective v - ∑ j, (sample j).regTime`. -/
theorem IsOfflineMILPFeasible.toSampleSchedule [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} {M : ℝ} {B : ℕ} {v : OfflineMILPVars ι B}
    (hδ : 0 ≤ spec.cycleTime) (hmilp : IsOfflineMILPFeasible sample spec M v) :
    ∃ sched : BatchSchedule ι,
      sched.numBatches = B ∧
        IsSampleScheduleFeasible sample spec sched ∧
        (∀ j : ι, scheduleCompletion sample spec.cycleTime sched j = v.C j) ∧
        totalPatientTAT sample spec.cycleTime sched =
          offlineMILPObjective v - ∑ j : ι, (sample j).regTime := by
  rw [isOfflineMILPFeasible_iff] at hmilp
  obtain ⟨sched, hB, _, hfeas, hC, _⟩ := hmilp.toBatchSchedule hδ
  refine ⟨sched, hB, (isSampleScheduleFeasible_iff sample spec sched).mpr hfeas, ?_, ?_⟩
  · intro j
    rw [scheduleCompletion_apply, LabSample.completion_apply, ← hC j, BatchSchedule.jobEnd_apply]
  · rw [totalPatientTAT_eq_sum_completion_sub, offlineMILPObjective_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scheduleCompletion_apply, LabSample.completion_apply, ← hC j, BatchSchedule.jobEnd_apply]

/-- Pads a nonempty feasible schedule `sched` with `sched.numBatches ≤ B` up to `B` batches by
appending empty batches spaced by `spec.cycleTime`. -/
private def padBatchSchedule {ι : Type*} {B : ℕ} (sched : BatchSchedule ι)
    (hpos : 0 < sched.numBatches) (hle : sched.numBatches ≤ B) (δ : ℝ) : BatchSchedule ι where
  numBatches := B
  start := fun b ↦
    if hb : b.1 < sched.numBatches then sched.start ⟨b.1, hb⟩
    else sched.start ⟨sched.numBatches - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ +
      ((b.1 - (sched.numBatches - 1) : ℕ) : ℝ) * δ
  assign := fun j ↦ ⟨(sched.assign j).1, lt_of_lt_of_le (sched.assign j).isLt hle⟩

private lemma isSampleScheduleFeasible_padBatchSchedule [Fintype ι] {B : ℕ}
    {sample : ι → LabSample} {spec : CentrifugeSpec} (hδ : 0 ≤ spec.cycleTime)
    {sched : BatchSchedule ι} (hpos : 0 < sched.numBatches) (hle : sched.numBatches ≤ B)
    (hfeas : IsSampleScheduleFeasible sample spec sched) :
    IsSampleScheduleFeasible sample spec (padBatchSchedule (B := B) sched hpos hle spec.cycleTime) ∧
      ∀ j : ι,
        (padBatchSchedule (B := B) sched hpos hle spec.cycleTime).jobStart j =
          sched.jobStart j := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas ⊢
  let sched' := padBatchSchedule (B := B) sched hpos hle spec.cycleTime
  have hjob : ∀ j : ι, sched'.jobStart j = sched.jobStart j := fun j ↦ by
    rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply]
    dsimp [sched', padBatchSchedule]
    split_ifs with h
    · rfl
    · exact absurd (sched.assign j).isLt h
  have hsep : ∀ i j : Fin B, i < j → sched'.start i + spec.cycleTime ≤ sched'.start j := by
    intro i j hij
    dsimp [sched', padBatchSchedule]
    split_ifs with hi hj hj
    · exact hfeas.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.mk_lt_mk.mpr hij)
    · have hik : (⟨i.1, hi⟩ : Fin sched.numBatches) ≤ ⟨sched.numBatches - 1, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      have hstart_le : sched.start ⟨i.1, hi⟩ ≤
          sched.start ⟨sched.numBatches - 1, by omega⟩ := by
        rcases eq_or_lt_of_le hik with heq | hlt
        · rw [heq]
        · have hs := hfeas.1 ⟨i.1, hi⟩ ⟨sched.numBatches - 1, by omega⟩ hlt; linarith
      have hcoef : (1 : ℝ) ≤ ((j.1 - (sched.numBatches - 1) : ℕ) : ℝ) := by
        have hnat : 1 ≤ j.1 - (sched.numBatches - 1) := by omega
        exact_mod_cast hnat
      nlinarith
    · exfalso; have hij' : i.1 < j.1 := hij; omega
    · have hk : ((i.1 - (sched.numBatches - 1) : ℕ) : ℝ) + 1 ≤
          ((j.1 - (sched.numBatches - 1) : ℕ) : ℝ) := by
        have hij' : i.1 < j.1 := hij
        have hnat : i.1 - (sched.numBatches - 1) + 1 ≤ j.1 - (sched.numBatches - 1) := by omega
        exact_mod_cast hnat
      nlinarith
  refine ⟨⟨hsep, fun j ↦ by rw [hjob j]; exact hfeas.2.1 j, fun b ↦ ?_⟩, hjob⟩
  rw [BatchSchedule.batchLoad_def]
  by_cases hb : b.1 < sched.numBatches
  · have hfilt : (Finset.univ.filter fun j : ι ↦ sched'.assign j = b) =
        Finset.univ.filter fun j : ι ↦ sched.assign j = ⟨b.1, hb⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; rfl
    rw [hfilt, ← BatchSchedule.batchLoad_def]; exact hfeas.2.2 ⟨b.1, hb⟩
  · have hfilt : (Finset.univ.filter fun j : ι ↦ sched'.assign j = b) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [sched', padBatchSchedule] at hval
      have hlt := (sched.assign j).isLt; omega
    rw [hfilt, Finset.card_empty]; exact Nat.zero_le _

/-- Forward MILP embedding at `B = Fintype.card ι`: every feasible `BatchSchedule ι` with
`0 < spec.cycleTime` reduces to a feasible canonical schedule embedding into
`OfflineMILPVars ι (Fintype.card ι)` with identical total patient TAT whenever `M` dominates its
batch-start span. -/
theorem IsSampleScheduleFeasible.toOfflineMILPVars [Fintype ι] {sample : ι → LabSample}
    {spec : CentrifugeSpec} (hδ : 0 < spec.cycleTime) {sched : BatchSchedule ι}
    (hfeas : IsSampleScheduleFeasible sample spec sched) :
    ∃ (sched' : BatchSchedule ι) (M₀ : ℝ),
      0 ≤ M₀ ∧
      IsSampleScheduleFeasible sample spec sched' ∧
      sched'.numBatches ≤ Fintype.card ι ∧
      totalPatientTAT sample spec.cycleTime sched' = totalPatientTAT sample spec.cycleTime sched ∧
      ∀ M ≥ M₀, ∃ v : OfflineMILPVars ι (Fintype.card ι),
        IsOfflineMILPFeasible sample spec M v ∧
        offlineMILPObjective v - ∑ j : ι, (sample j).regTime =
          totalPatientTAT sample spec.cycleTime sched := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hfeas
  have hdisj : ∀ i j : Fin sched.numBatches, i ≠ j →
      0 < sched.batchLoad i → 0 < sched.batchLoad j →
      sched.start i + spec.cycleTime ≤ sched.start j ∨
        sched.start j + spec.cycleTime ≤ sched.start i := by
    intro i j hij _ _
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hfeas.1 i j hlt)
    · exact Or.inr (hfeas.1 j i hgt)
  obtain ⟨sched', hfeas', hpos', hjob', hcard'⟩ :=
    exists_ordered_nonempty_of_disjoint hδ sched hdisj hfeas.2.1 hfeas.2.2
  have htat_eq : totalPatientTAT sample spec.cycleTime sched' =
      totalPatientTAT sample spec.cycleTime sched := by
    rw [totalPatientTAT_def, totalPatientTAT_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, hjob' j]
  by_cases hemp : IsEmpty ι
  · refine ⟨sched', 0, le_rfl, (isSampleScheduleFeasible_iff sample spec sched').mpr hfeas',
      hcard', htat_eq, fun M _ ↦ ?_⟩
    let v : OfflineMILPVars ι (Fintype.card ι) :=
      { y := fun j ↦ hemp.elim j, C := fun j ↦ hemp.elim j
        S := fun b ↦ Fin.elim0 (Fin.cast (by rw [Fintype.card_eq_zero]) b) }
    refine ⟨v, ?_, by simp [offlineMILPObjective_def, totalPatientTAT_def]⟩
    rw [isOfflineMILPFeasible_iff, satisfiesBatchMILP_iff]
    refine ⟨fun j ↦ hemp.elim j, fun j ↦ hemp.elim j, fun i _ _ ↦ ?_,
      fun j ↦ hemp.elim j, fun b ↦ ?_, fun j ↦ hemp.elim j, fun j ↦ hemp.elim j⟩
    · exact Fin.elim0 (Fin.cast (by rw [Fintype.card_eq_zero]) i)
    · exact Fin.elim0 (Fin.cast (by rw [Fintype.card_eq_zero]) b)
  · obtain ⟨j₀⟩ := not_isEmpty_iff.mp hemp
    have hnb_pos : 0 < sched'.numBatches :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (sched'.assign j₀).isLt
    let pad := padBatchSchedule (B := Fintype.card ι) sched' hnb_pos hcard' spec.cycleTime
    have hpad := isSampleScheduleFeasible_padBatchSchedule (B := Fintype.card ι) hδ.le hnb_pos
      hcard' ((isSampleScheduleFeasible_iff sample spec sched').mpr hfeas')
    have hne_pair : (Finset.univ : Finset (ι × Fin (Fintype.card ι))).Nonempty :=
      ⟨(j₀, ⟨0, hnb_pos.trans_le hcard'⟩), Finset.mem_univ _⟩
    let M₀ : ℝ :=
      (Finset.univ : Finset (ι × Fin (Fintype.card ι))).sup' hne_pair
        fun p ↦ |pad.jobStart p.1 - pad.start p.2|
    have hM₀_nn : 0 ≤ M₀ :=
      (abs_nonneg _).trans (Finset.le_sup' (fun p : ι × Fin (Fintype.card ι) ↦
        |pad.jobStart p.1 - pad.start p.2|) (Finset.mem_univ (j₀, ⟨0, hnb_pos.trans_le hcard'⟩)))
    refine ⟨sched', M₀, hM₀_nn, (isSampleScheduleFeasible_iff sample spec sched').mpr hfeas',
      hcard', htat_eq, fun M hM ↦ ?_⟩
    have hM_pt : ∀ j (b : Fin (Fintype.card ι)), |pad.jobStart j - pad.start b| ≤ M := fun j b ↦
      (Finset.le_sup' (fun p : ι × Fin (Fintype.card ι) ↦ |pad.jobStart p.1 - pad.start p.2|)
        (Finset.mem_univ (j, b))).trans hM
    have hmilp :=
      ((isSampleScheduleFeasible_iff sample spec pad).mp hpad.1).toSatisfiesBatchMILP
        (p := fun j ↦ (sample j).procTime) hM_pt
    let v : OfflineMILPVars ι (Fintype.card ι) :=
      { y := fun j b ↦ @ite ℝ (pad.assign j = b) (instDecidableEqFin pad.numBatches _ _) 1 0
        C := fun j ↦ pad.jobEnd spec.cycleTime j + (sample j).procTime
        S := pad.start }
    refine ⟨v, ?_, ?_⟩
    · rw [isOfflineMILPFeasible_iff]; dsimp only [v, pad, padBatchSchedule] at hmilp ⊢; exact hmilp
    · rw [offlineMILPObjective_def, ← htat_eq, totalPatientTAT_eq_sum_completion_sub]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_eq : v.C j = (sched'.jobStart j + spec.cycleTime) + (sample j).procTime := by
        dsimp only [v]; rw [BatchSchedule.jobEnd_apply, hpad.2 j]
      rw [hv_eq, scheduleCompletion_apply, LabSample.completion_apply]

end OfflineMILPModel

/-! ### Appendix A.1 batch-count bound `B = min |J| ⌊86400 / δ⌋` counterexamples -/

section BatchBoundErrata

/-- For `dxA5000Spec` (`δ = 900` s), `⌊86400 / δ⌋ = 96`, so `printedMaxBatches ι dxA5000Spec ≤ 96`.
-/
lemma printedMaxBatches_dxA5000Spec_le (ι : Type*) [Fintype ι] :
    printedMaxBatches ι dxA5000Spec ≤ 96 := by
  rw [printedMaxBatches_def, secondsPerDay_def, dxA5000Spec_cycleTime]
  have hfl : Nat.floor ((86400 : ℝ) / 900) = 96 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl]; exact min_le_right _ _

/-- Appendix A.1 (`main_arxiv.tex` L1476–1479) infeasibility counterexample: with `dxA5000Spec`
(`N = 56`, `δ = 900` s) and `5377 = 96 * 56 + 1` regular identical samples arriving at `t = 0`,
repaired MILP bound `B = 5377` admits a feasible MILP and schedule, whereas the printed batch
bound `printedMaxBatches = 96` is strictly infeasible for every Big-`M` parameter `M : ℝ`. -/
theorem offlineMILP_batchBound_infeasible :
    let sample : Fin 5377 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 0, procTime := 300, priority := .routine, ward := 0 }
    (∀ j, IsSampleTimingRegular (sample j)) ∧
      IsCentrifugeSpecRegular dxA5000Spec ∧
      printedMaxBatches (Fin 5377) dxA5000Spec = 96 ∧
      (∃ M : ℝ, ∃ v : OfflineMILPVars (Fin 5377) 5377,
        IsOfflineMILPFeasible sample dxA5000Spec M v) ∧
      (∀ (M : ℝ) (v : OfflineMILPVars (Fin 5377) (printedMaxBatches (Fin 5377) dxA5000Spec)),
        ¬ IsOfflineMILPFeasible sample dxA5000Spec M v) := by
  intro sample
  have hfl : Nat.floor ((86400 : ℝ) / 900) = 96 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hB : printedMaxBatches (Fin 5377) dxA5000Spec = 96 := by
    rw [printedMaxBatches_def, secondsPerDay_def, dxA5000Spec_cycleTime, hfl, Fintype.card_fin]
    exact min_eq_right (by omega)
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl, by norm_num⟩, isCentrifugeSpecRegular_dxA5000Spec, hB, ?_, ?_⟩
  · let sched : BatchSchedule (Fin 5377) :=
      { numBatches := 97
        start := fun b ↦ (b.1 : ℝ) * 900
        assign := fun j ↦ ⟨j.1 / 56, by omega⟩ }
    have hfeas : IsSampleScheduleFeasible sample dxA5000Spec sched := by
      rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
      refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
      · have hij' : i.1 + 1 ≤ j.1 := hij
        have hcast : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij'
        have hs : ∀ k : Fin sched.numBatches, sched.start k = (k.1 : ℝ) * 900 := fun _ ↦ rfl
        rw [hs i, hs j, dxA5000Spec_cycleTime]
        linarith
      · have hj_arr : (sample j).arrival = 0 := by
          rw [LabSample.arrival_apply]
          change (0 : ℝ) + 0 = 0
          ring
        have hj_st : sched.jobStart j = ((j.1 / 56 : ℕ) : ℝ) * 900 := rfl
        rw [hj_arr, hj_st]
        positivity
      · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
        have hsub : (Finset.univ.filter fun j : Fin 5377 ↦ sched.assign j = b) ⊆
            Finset.image (fun k : Fin 56 ↦ (⟨min (56 * b.1 + k.1) 5376, by omega⟩ : Fin 5377))
              Finset.univ := by
          intro j hj
          have hjb := (Finset.mem_filter.mp hj).2
          have hdiv : j.1 / 56 = b.1 := congrArg Fin.val hjb
          have hk : j.1 % 56 < 56 := Nat.mod_lt _ (by decide)
          refine Finset.mem_image.mpr ⟨⟨j.1 % 56, hk⟩, Finset.mem_univ _, Fin.ext ?_⟩
          have hj_eq : 56 * b.1 + j.1 % 56 = j.1 := by omega
          dsimp only
          rw [hj_eq, min_eq_left (by omega)]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_fin]))
    obtain ⟨_, M₀, _, _, _, _, hM⟩ :=
      hfeas.toOfflineMILPVars (by rw [dxA5000Spec_cycleTime]; norm_num)
    obtain ⟨v, hvm, _⟩ := hM M₀ le_rfl
    exact ⟨M₀, v.cast (Fintype.card_fin 5377),
      (isOfflineMILPFeasible_cast sample dxA5000Spec M₀ (Fintype.card_fin 5377) v).mpr hvm⟩
  · intro M v hvm
    rw [isOfflineMILPFeasible_iff, satisfiesBatchMILP_iff] at hvm
    have hsum1 : ∑ j : Fin 5377, ∑ b : Fin (printedMaxBatches (Fin 5377) dxA5000Spec),
        v.y j b = (5377 : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hvm.2.2.2.1 j, Finset.sum_const, Finset.card_fin]
      norm_num
    have hsum2 : ∑ b : Fin (printedMaxBatches (Fin 5377) dxA5000Spec),
        ∑ j : Fin 5377, v.y j b ≤ (5376 : ℝ) := by
      have hcap : ∀ b : Fin (printedMaxBatches (Fin 5377) dxA5000Spec),
          ∑ j : Fin 5377, v.y j b ≤ (56 : ℝ) := fun b ↦ by
        have hb := hvm.2.2.2.2.1 b
        rwa [dxA5000Spec_capacity] at hb
      calc
        ∑ b : Fin (printedMaxBatches (Fin 5377) dxA5000Spec), ∑ j : Fin 5377, v.y j b
            ≤ ∑ _b : Fin (printedMaxBatches (Fin 5377) dxA5000Spec), (56 : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ hcap b
        _ = (printedMaxBatches (Fin 5377) dxA5000Spec : ℝ) * 56 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 5376 := by rw [hB]; norm_num
    rw [Finset.sum_comm] at hsum1
    linarith

/-- Appendix A.1 (`main_arxiv.tex` L1476–1479) suboptimality counterexample: on `97` regular daily
samples under `dxA5000Spec` with arrivals `a_j = 900 * j` (`j < 96`) and `a_{96} = 86399 < 86400`,
the repaired MILP bound `B = 97` achieves a schedule and MILP strictly outperforming every feasible
`96`-batch schedule (or MILP) by at least `898` seconds in total patient TAT. -/
theorem offlineMILP_batchBound_suboptimal :
    let arr : Fin 97 → ℝ := fun j ↦ if j.1 < 96 then (j.1 : ℝ) * 900 else 86399
    let sample : Fin 97 → LabSample := fun j ↦
      { regTime := 0, transportTime := arr j, procTime := 300, priority := .routine, ward := 0 }
    (∀ j, IsSampleTimingRegular (sample j) ∧ (sample j).arrival < secondsPerDay) ∧
      IsCentrifugeSpecRegular dxA5000Spec ∧
      printedMaxBatches (Fin 97) dxA5000Spec = 96 ∧
      ∃ (M₀ : ℝ) (vOpt : OfflineMILPVars (Fin 97) 97),
        IsOfflineMILPFeasible sample dxA5000Spec M₀ vOpt ∧
        ∀ (M : ℝ) (v96 : OfflineMILPVars (Fin 97) (printedMaxBatches (Fin 97) dxA5000Spec)),
          IsOfflineMILPFeasible sample dxA5000Spec M v96 →
            offlineMILPObjective vOpt + 898 ≤ offlineMILPObjective v96 := by
  intro arr sample
  have hfl : Nat.floor ((86400 : ℝ) / 900) = 96 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hB : printedMaxBatches (Fin 97) dxA5000Spec = 96 := by
    rw [printedMaxBatches_def, secondsPerDay_def, dxA5000Spec_cycleTime, hfl, Fintype.card_fin]
    exact min_eq_right (by omega)
  have hreg : ∀ j : Fin 97, IsSampleTimingRegular (sample j) ∧ (sample j).arrival < secondsPerDay :=
    fun j ↦ by
      have hj : j.1 ≤ 96 := by omega
      simp only [sample, isSampleTimingRegular_iff, LabSample.arrival_apply, secondsPerDay_def, arr]
      split_ifs with hlt
      · have hj95 : (j.1 : ℝ) ≤ 95 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
        refine ⟨⟨le_rfl, by positivity, by norm_num⟩, ?_⟩
        linarith
      · exact ⟨⟨le_rfl, by norm_num, by norm_num⟩, by norm_num⟩
  let schedOpt : BatchSchedule (Fin 97) :=
    { numBatches := 97
      start := fun b ↦ (b.1 : ℝ) * 900
      assign := fun j ↦ j }
  have hfeasOpt : IsSampleScheduleFeasible sample dxA5000Spec schedOpt := by
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hc : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      have hs : ∀ k : Fin schedOpt.numBatches, schedOpt.start k = (k.1 : ℝ) * 900 := fun _ ↦ rfl
      rw [hs i, hs j, dxA5000Spec_cycleTime]
      linarith
    · simp only [BatchSchedule.jobStart_apply, schedOpt, sample, LabSample.arrival_apply, zero_add,
        arr]
      split_ifs with hlt
      · exact le_rfl
      · have hj96 : j.1 = 96 := by omega
        rw [hj96]; norm_num
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      have hcard : (Finset.univ.filter fun j : Fin 97 ↦ j = b).card ≤ 1 := by
        rw [Finset.filter_eq']
        simp
      exact hcard.trans (by decide)
  obtain ⟨_, M₀, _, _, _, _, hM⟩ :=
    hfeasOpt.toOfflineMILPVars (by rw [dxA5000Spec_cycleTime]; norm_num)
  obtain ⟨vOpt, hvOpt_m, hvOpt_obj⟩ := hM M₀ le_rfl
  have hvOpt_val : offlineMILPObjective vOpt = (∑ j : Fin 97, arr j) + 116401 := by
    have htat_opt : totalPatientTAT sample dxA5000Spec.cycleTime schedOpt =
        (∑ j : Fin 97, arr j) + 116401 := by
      rw [totalPatientTAT_def]
      have hterm : ∀ j : Fin 97,
          schedulePatientTAT sample dxA5000Spec.cycleTime schedOpt j =
            arr j + (if j.1 < 96 then 0 else 1) + 1200 := fun j ↦ by
        simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
          LabSample.completion_apply, BatchSchedule.jobStart_apply, schedOpt, sample,
          dxA5000Spec_cycleTime, arr]
        split_ifs with hlt
        · ring
        · have hj96 : j.1 = 96 := by omega
          rw [hj96]; norm_num
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 97, (if j.1 < 96 then (0 : ℝ) else 1) = 1 := by
        have hite : ∀ j : Fin 97, (if j.1 < 96 then (0 : ℝ) else 1) =
            if j = ⟨96, by decide⟩ then (1 : ℝ) else 0 := fun j ↦ by
          by_cases hlt : j.1 < 96
          · have hne : j ≠ ⟨96, by decide⟩ := fun h ↦ by rw [h] at hlt; simp at hlt
            (split_ifs; simp_all)
          · have hj96 : j.1 = 96 := by omega
            have heq : j = ⟨96, by decide⟩ := Fin.ext hj96
            (split_ifs; simp_all)
        simp_rw [hite]
        simp
      have h1200 : ∑ _j : Fin 97, (1200 : ℝ) = 116400 := by
        rw [Finset.sum_const, Finset.card_fin]; norm_num
      rw [h1, h1200]
      ring
    have hreg_sum : ∑ j : Fin 97, (sample j).regTime = 0 := by
      rw [Finset.sum_congr rfl fun j _ ↦ rfl]
      simp [sample]
    linarith
  refine ⟨hreg, isCentrifugeSpecRegular_dxA5000Spec, hB, M₀,
    vOpt.cast (Fintype.card_fin 97),
    (isOfflineMILPFeasible_cast sample dxA5000Spec M₀ (Fintype.card_fin 97) vOpt).mpr hvOpt_m, ?_⟩
  intro M v96 hv96
  obtain ⟨sched, hB', hfeas, hC, htat⟩ :=
    hv96.toSampleSchedule (by rw [dxA5000Spec_cycleTime]; norm_num)
  have hlt_card : Fintype.card (Fin sched.numBatches) < Fintype.card (Fin 97) := by
    simp only [Fintype.card_fin, hB', hB]; decide
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt sched.assign hlt_card
  have hgap : ∀ {a b : Fin 97}, a < b → sched.assign a = sched.assign b →
      arr a + 899 ≤ sched.jobStart a := by
    intro a b hab heq'
    have hrel_b := ((isSampleScheduleFeasible_iff sample dxA5000Spec sched).mp hfeas).2.1 b
    have hs_eq : sched.jobStart a = sched.jobStart b := by
      simp only [BatchSchedule.jobStart_apply, heq']
    rw [hs_eq]
    simp only [sample, LabSample.arrival_apply, zero_add] at hrel_b
    have hge_ab : arr a + 899 ≤ arr b := by
      simp only [arr]
      split_ifs with ha hb hb
      · have hcast : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hab
        linarith
      · have ha95 : (a.1 : ℝ) ≤ 95 := by exact_mod_cast Nat.lt_succ_iff.mp ha
        linarith
      · exfalso; have h1 : a.1 < b.1 := hab; omega
      · exfalso; have h1 : a.1 < b.1 := hab; omega
    linarith
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 97, arr k₀ + 899 ≤ sched.jobStart k₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, hgap hlt heq⟩
    · exact ⟨j, hgap hgt heq.symm⟩
  have hrel_all : ∀ k : Fin 97, arr k ≤ sched.jobStart k := fun k ↦ by
    have hk := ((isSampleScheduleFeasible_iff sample dxA5000Spec sched).mp hfeas).2.1 k
    simpa [sample, LabSample.arrival_apply] using hk
  have hsum_start : (∑ k : Fin 97, arr k) + 899 ≤ ∑ k : Fin 97, sched.jobStart k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrem : ∑ k ∈ Finset.univ.erase k₀, arr k ≤ ∑ k ∈ Finset.univ.erase k₀, sched.jobStart k :=
      Finset.sum_le_sum fun k _ ↦ hrel_all k
    linarith
  have hobj96 : offlineMILPObjective v96 = (∑ k : Fin 97, sched.jobStart k) + 116400 := by
    rw [offlineMILPObjective_def]
    have hC' : ∀ k : Fin 97, v96.C k = sched.jobStart k + 1200 := fun k ↦ by
      rw [← hC k, scheduleCompletion_apply, LabSample.completion_apply, dxA5000Spec_cycleTime]
      dsimp only [sample]
      ring
    simp_rw [hC', Finset.sum_add_distrib]
    have h1200 : ∑ _k : Fin 97, (1200 : ℝ) = 116400 := by
      rw [Finset.sum_const, Finset.card_fin]; norm_num
    rw [h1200]
  have hvOpt_eq : offlineMILPObjective (vOpt.cast (Fintype.card_fin 97)) =
      (∑ j : Fin 97, arr j) + 116401 := by
    rw [offlineMILPObjective_cast]
    exact hvOpt_val
  linarith

end BatchBoundErrata

/-! ### Three-stage hierarchical optimization schema (Algorithm 1) -/

section HierarchicalSchema

variable {ι : Type*}

/-- Upper-bound hierarchical extension feasibility (Section 4.5, `L908`, `L1494`): a
schedule `sched` on extended subset `{j : ι // Q j}` respects previous-stage completions `CP` if
it is centrifuge-feasible and every previously scheduled sample `j` completes at or before `CP j`.
-/
def IsHierarchicalExtensionFeasible (sample : ι → LabSample)
    (spec : CentrifugeSpec) {P Q : ι → Prop} [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    (CP : {j : ι // P j} → ℝ) (sched : BatchSchedule {j : ι // Q j}) : Prop :=
  IsSampleScheduleFeasible (fun j : {j : ι // Q j} ↦ sample j.1) spec sched ∧
    ∀ j : {j : ι // P j},
      scheduleCompletion (fun k : {k : ι // Q k} ↦ sample k.1) spec.cycleTime sched
        ⟨j.1, hPQ j.1 j.2⟩ ≤ CP j

lemma isHierarchicalExtensionFeasible_def (sample : ι → LabSample)
    (spec : CentrifugeSpec) {P Q : ι → Prop} [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    (CP : {j : ι // P j} → ℝ) (sched : BatchSchedule {j : ι // Q j}) :
    IsHierarchicalExtensionFeasible sample spec hPQ CP sched =
      (IsSampleScheduleFeasible (fun j : {j : ι // Q j} ↦ sample j.1) spec sched ∧
        ∀ j : {j : ι // P j},
          scheduleCompletion (fun k : {k : ι // Q k} ↦ sample k.1) spec.cycleTime sched
            ⟨j.1, hPQ j.1 j.2⟩ ≤ CP j) := rfl

/-- Completion-freezing variant (`L1494`) requiring exact equality `C_j = CP_j` for `j ∈ P`. -/
def IsFrozenExtensionFeasible (sample : ι → LabSample)
    (spec : CentrifugeSpec) {P Q : ι → Prop} [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    (CP : {j : ι // P j} → ℝ) (sched : BatchSchedule {j : ι // Q j}) : Prop :=
  IsSampleScheduleFeasible (fun j : {j : ι // Q j} ↦ sample j.1) spec sched ∧
    ∀ j : {j : ι // P j},
      scheduleCompletion (fun k : {k : ι // Q k} ↦ sample k.1) spec.cycleTime sched
        ⟨j.1, hPQ j.1 j.2⟩ = CP j

lemma isFrozenExtensionFeasible_def (sample : ι → LabSample)
    (spec : CentrifugeSpec) {P Q : ι → Prop} [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    (CP : {j : ι // P j} → ℝ) (sched : BatchSchedule {j : ι // Q j}) :
    IsFrozenExtensionFeasible sample spec hPQ CP sched =
      (IsSampleScheduleFeasible (fun j : {j : ι // Q j} ↦ sample j.1) spec sched ∧
        ∀ j : {j : ι // P j},
          scheduleCompletion (fun k : {k : ι // Q k} ↦ sample k.1) spec.cycleTime sched
            ⟨j.1, hPQ j.1 j.2⟩ = CP j) := rfl

/-- Restriction of a schedule on `{j // Q j}` to subset `{j // P j}`. -/
def restrictSubSchedule {P Q : ι → Prop} (hPQ : ∀ j, P j → Q j)
    (sched : BatchSchedule {j : ι // Q j}) : BatchSchedule {j : ι // P j} where
  numBatches := sched.numBatches
  start := sched.start
  assign := fun j ↦ sched.assign ⟨j.1, hPQ j.1 j.2⟩

private lemma isSampleScheduleFeasible_restrictSubSchedule
    {sample : ι → LabSample} {spec : CentrifugeSpec} {P Q : ι → Prop}
    [Fintype {j : ι // P j}] [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    {sched : BatchSchedule {j : ι // Q j}}
    (h : IsSampleScheduleFeasible (fun j : {j : ι // Q j} ↦ sample j.1) spec sched) :
    IsSampleScheduleFeasible (fun j : {j : ι // P j} ↦ sample j.1) spec
      (restrictSubSchedule hPQ sched) := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at h ⊢
  refine ⟨h.1, fun j ↦ h.2.1 ⟨j.1, hPQ j.1 j.2⟩, fun b ↦ ?_⟩
  let b' : Fin sched.numBatches := b
  let incl : {j : ι // P j} ↪ {j : ι // Q j} :=
    ⟨fun j ↦ ⟨j.1, hPQ j.1 j.2⟩, fun _ _ heq ↦ Subtype.ext (congrArg (fun x ↦ x.1) heq)⟩
  have hsub : (Finset.univ.filter fun j : {j : ι // P j} ↦
      (restrictSubSchedule hPQ sched).assign j = b).map incl ⊆
      Finset.univ.filter fun j : {j : ι // Q j} ↦ sched.assign j = b' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hj).2
  have hcard : (restrictSubSchedule hPQ sched).batchLoad b ≤ sched.batchLoad b' := by
    rw [BatchSchedule.batchLoad_def, BatchSchedule.batchLoad_def]
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact hcard.trans (h.2.2 b')

/-- Equivalence between completion-freezing and upper-bound constraints (`L1494`): whenever
`sP` achieves minimum `totalPatientTAT` among all feasible schedules on `{j // P j}`, every
upper-bound feasible extension on `{j // Q j}` automatically preserves exact completion times
`C_j = scheduleCompletion ... sP j` for every `j ∈ P`. -/
theorem isFrozenExtensionFeasible_iff_of_minTotalTAT
    {sample : ι → LabSample} {spec : CentrifugeSpec} {P Q : ι → Prop}
    [Fintype {j : ι // P j}] [Fintype {j : ι // Q j}] (hPQ : ∀ j, P j → Q j)
    {sP : BatchSchedule {j : ι // P j}}
    (hoptP : ∀ t : BatchSchedule {j : ι // P j},
      IsSampleScheduleFeasible (fun j ↦ sample j.1) spec t →
        totalPatientTAT (fun j ↦ sample j.1) spec.cycleTime sP ≤
          totalPatientTAT (fun j ↦ sample j.1) spec.cycleTime t)
    (sched : BatchSchedule {j : ι // Q j}) :
    IsFrozenExtensionFeasible sample spec hPQ
        (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime sP) sched ↔
      IsHierarchicalExtensionFeasible sample spec hPQ
        (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime sP) sched := by
  classical
  let sP' := restrictSubSchedule hPQ sched
  constructor
  · intro ⟨hs, hfz⟩
    exact ⟨hs, fun j ↦ (hfz j).le⟩
  · intro ⟨hs, hub⟩
    refine ⟨hs, fun j ↦ ?_⟩
    have hopt := hoptP sP' (isSampleScheduleFeasible_restrictSubSchedule hPQ hs)
    have hC_sub : ∀ k : {k : ι // P k},
        scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sP' k =
          scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sched ⟨k.1, hPQ k.1 k.2⟩ :=
      fun _ ↦ rfl
    rw [totalPatientTAT_eq_sum_completion_sub, totalPatientTAT_eq_sum_completion_sub] at hopt
    have hsum_le : ∑ k : {k : ι // P k},
        scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sP k ≤
          ∑ k : {k : ι // P k},
            scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sched ⟨k.1, hPQ k.1 k.2⟩ := by
      simp_rw [← hC_sub]
      linarith
    have hpt_le : ∀ k ∈ (Finset.univ : Finset {k : ι // P k}),
        scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sched ⟨k.1, hPQ k.1 k.2⟩ ≤
          scheduleCompletion (fun m ↦ sample m.1) spec.cycleTime sP k := fun k _ ↦ hub k
    exact (Finset.sum_eq_sum_iff_of_le hpt_le).mp
      (le_antisymm (Finset.sum_le_sum hpt_le) hsum_le) j (Finset.mem_univ j)

/-- Extracts sorted batch start times `C_j - δ - p_j` from sample completions
(Algorithm 1, `L953`). -/
noncomputable def extractBatchStarts (sample : ι → LabSample) (δ : ℝ) (C : ι → ℝ)
    (samples : List ι) : List ℝ := by
  classical
  exact (samples.map fun j ↦ C j - δ - (sample j).procTime).mergeSort
    fun a b ↦ decide (a ≤ b)

/-- Every extracted start time from `scheduleCompletion` recovers `sched.jobStart j` in sorted
order. -/
theorem mem_extractBatchStarts_iff (sample : ι → LabSample) (δ : ℝ)
    (sched : BatchSchedule ι) (samples : List ι) (t : ℝ) :
    t ∈ extractBatchStarts sample δ (scheduleCompletion sample δ sched) samples ↔
      ∃ j ∈ samples, sched.jobStart j = t := by
  classical
  rw [extractBatchStarts, (List.mergeSort_perm _ _).mem_iff, List.mem_map]
  simp only [scheduleCompletion_apply, LabSample.completion_apply]
  constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, by linarith⟩

/-- Extracted batch start list from `extractBatchStarts` is monotonically sorted (`L953`). -/
theorem pairwise_extractBatchStarts (sample : ι → LabSample) (δ : ℝ) (C : ι → ℝ)
    (samples : List ι) :
    (extractBatchStarts sample δ C samples).Pairwise (· ≤ ·) := by
  classical
  have hp := List.pairwise_mergeSort (le := fun a b : ℝ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    (samples.map fun j ↦ C j - δ - (sample j).procTime)
  exact hp.imp (by simp only [decide_eq_true_eq]; exact fun h ↦ h)

/-- Priority-stage subset predicates matching lines 1, 3, and 7 of Algorithm 1. -/
def isVitalStage (sample : ι → LabSample) (j : ι) : Prop :=
  (sample j).priority = .vital

lemma isVitalStage_iff (sample : ι → LabSample) (j : ι) :
    isVitalStage sample j ↔ (sample j).priority = .vital := Iff.rfl

/-- Decidability of `isVitalStage sample` inherited from `DecidableEq Priority`. -/
instance instDecidablePredIsVitalStage (sample : ι → LabSample) :
    DecidablePred (isVitalStage sample) :=
  fun j ↦ inferInstanceAs (Decidable ((sample j).priority = .vital))

/-- Stage-2 predicate (`vital` or `statim`) in Algorithm 1. -/
def isStatimStage (sample : ι → LabSample) (j : ι) : Prop :=
  (sample j).priority = .vital ∨ (sample j).priority = .statim

lemma isStatimStage_iff (sample : ι → LabSample) (j : ι) :
    isStatimStage sample j ↔ (sample j).priority = .vital ∨ (sample j).priority = .statim :=
  Iff.rfl

/-- Decidability of `isStatimStage sample` inherited from `DecidableEq Priority`. -/
instance instDecidablePredIsStatimStage (sample : ι → LabSample) :
    DecidablePred (isStatimStage sample) :=
  fun j ↦ inferInstanceAs (Decidable ((sample j).priority = .vital ∨ (sample j).priority = .statim))

lemma isVitalStage_imp_isStatimStage (sample : ι → LabSample) (j : ι) :
    isVitalStage sample j → isStatimStage sample j := Or.inl

/-- Restriction of a schedule on `ι` to predicate subset `{j : ι // P j}`. -/
def restrictFullSchedule {P : ι → Prop} (sched : BatchSchedule ι) :
    BatchSchedule {j : ι // P j} where
  numBatches := sched.numBatches
  start := sched.start
  assign := fun j ↦ sched.assign j.1

lemma restrictFullSchedule_jobStart {P : ι → Prop} (sched : BatchSchedule ι)
    (j : {j : ι // P j}) :
    (restrictFullSchedule sched).jobStart j = sched.jobStart j.1 := rfl

/-- Restriction of a sample-feasible schedule to `{j : ι // P j}` remains sample-feasible. -/
lemma isSampleScheduleFeasible_restrictFullSchedule [Fintype ι]
    {sample : ι → LabSample} {spec : CentrifugeSpec} {P : ι → Prop} [Fintype {j : ι // P j}]
    {sched : BatchSchedule ι} (h : IsSampleScheduleFeasible sample spec sched) :
    IsSampleScheduleFeasible (fun j : {j : ι // P j} ↦ sample j.1) spec
      (restrictFullSchedule sched) := by
  classical
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at h ⊢
  refine ⟨h.1, fun j ↦ h.2.1 j.1, fun b ↦ ?_⟩
  let b' : Fin sched.numBatches := b
  have hsub : (Finset.univ.filter fun j : {j : ι // P j} ↦
      (restrictFullSchedule sched).assign j = b).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter fun j : ι ↦ sched.assign j = b' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simpa [restrictFullSchedule, b'] using (Finset.mem_filter.mp hj).2
  have hcard : (restrictFullSchedule sched).batchLoad b ≤ sched.batchLoad b' := by
    rw [BatchSchedule.batchLoad_def, BatchSchedule.batchLoad_def]
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact hcard.trans (h.2.2 b')

/-- Stage-1 (`vital`) optimality in Algorithm 1: `s₁` is feasible on vital samples and minimizes
`obj₁` over all feasible vital schedules. -/
def IsStage1Optimal [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (s₁ : BatchSchedule {j : ι // isVitalStage sample j}) : Prop :=
  IsSampleScheduleFeasible (fun j ↦ sample j.1) spec s₁ ∧
    ∀ t₁, IsSampleScheduleFeasible (fun j ↦ sample j.1) spec t₁ → obj₁ s₁ ≤ obj₁ t₁

lemma isStage1Optimal_def [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (s₁ : BatchSchedule {j : ι // isVitalStage sample j}) :
    IsStage1Optimal sample spec obj₁ s₁ =
      (IsSampleScheduleFeasible (fun j ↦ sample j.1) spec s₁ ∧
        ∀ t₁, IsSampleScheduleFeasible (fun j ↦ sample j.1) spec t₁ → obj₁ s₁ ≤ obj₁ t₁) := rfl

/-- Stage-2 (`statim`) optimality in Algorithm 1 (`L942–946`): `s₂` extends some stage-1 optimal
vital schedule without increasing vital completions and minimizes `obj₂` among all feasible
extensions of all stage-1 optimal vital schedules. -/
def IsStage2Optimal [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (obj₂ : BatchSchedule {j : ι // isStatimStage sample j} → ℝ)
    (s₂ : BatchSchedule {j : ι // isStatimStage sample j}) : Prop :=
  (∃ s₁, IsStage1Optimal sample spec obj₁ s₁ ∧
    IsHierarchicalExtensionFeasible sample spec (isVitalStage_imp_isStatimStage sample)
      (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime s₁) s₂) ∧
    ∀ u₁ u₂, IsStage1Optimal sample spec obj₁ u₁ →
      IsHierarchicalExtensionFeasible sample spec (isVitalStage_imp_isStatimStage sample)
        (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime u₁) u₂ →
        obj₂ s₂ ≤ obj₂ u₂

lemma isStage2Optimal_def [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (obj₂ : BatchSchedule {j : ι // isStatimStage sample j} → ℝ)
    (s₂ : BatchSchedule {j : ι // isStatimStage sample j}) :
    IsStage2Optimal sample spec obj₁ obj₂ s₂ =
      ((∃ s₁, IsStage1Optimal sample spec obj₁ s₁ ∧
        IsHierarchicalExtensionFeasible sample spec (isVitalStage_imp_isStatimStage sample)
          (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime s₁) s₂) ∧
        ∀ u₁ u₂, IsStage1Optimal sample spec obj₁ u₁ →
          IsHierarchicalExtensionFeasible sample spec (isVitalStage_imp_isStatimStage sample)
            (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime u₁) u₂ →
            obj₂ s₂ ≤ obj₂ u₂) := rfl

/-- Stage-3 (`routine`) optimality in Algorithm 1 (`L948–952`): `s₃` is globally feasible on `ι`,
extends some stage-2 optimal schedule `s₂` without increasing vital or statim completions, and
minimizes `obj₃` among all feasible extensions of all stage-2 optimal schedules. -/
def IsStage3Optimal [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (obj₂ : BatchSchedule {j : ι // isStatimStage sample j} → ℝ)
    (obj₃ : BatchSchedule ι → ℝ) (s₃ : BatchSchedule ι) : Prop :=
  (∃ s₂, IsStage2Optimal sample spec obj₁ obj₂ s₂ ∧
    IsSampleScheduleFeasible sample spec s₃ ∧
      ∀ j : {j : ι // isStatimStage sample j},
        scheduleCompletion sample spec.cycleTime s₃ j.1 ≤
          scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime s₂ j) ∧
    ∀ v₂ v₃, IsStage2Optimal sample spec obj₁ obj₂ v₂ →
      IsSampleScheduleFeasible sample spec v₃ →
      (∀ j : {j : ι // isStatimStage sample j},
        scheduleCompletion sample spec.cycleTime v₃ j.1 ≤
          scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime v₂ j) →
      obj₃ s₃ ≤ obj₃ v₃

lemma isStage3Optimal_def [Fintype ι] (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (obj₂ : BatchSchedule {j : ι // isStatimStage sample j} → ℝ)
    (obj₃ : BatchSchedule ι → ℝ) (s₃ : BatchSchedule ι) :
    IsStage3Optimal sample spec obj₁ obj₂ obj₃ s₃ =
      ((∃ s₂, IsStage2Optimal sample spec obj₁ obj₂ s₂ ∧
        IsSampleScheduleFeasible sample spec s₃ ∧
          ∀ j : {j : ι // isStatimStage sample j},
            scheduleCompletion sample spec.cycleTime s₃ j.1 ≤
              scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime s₂ j) ∧
        ∀ v₂ v₃, IsStage2Optimal sample spec obj₁ obj₂ v₂ →
          IsSampleScheduleFeasible sample spec v₃ →
          (∀ j : {j : ι // isStatimStage sample j},
            scheduleCompletion sample spec.cycleTime v₃ j.1 ≤
              scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime v₂ j) →
          obj₃ s₃ ≤ obj₃ v₃) := rfl

/-- `totalPatientTAT` is monotone nondecreasing in sample completion times. -/
theorem totalPatientTAT_mono_completion [Fintype ι] (sample : ι → LabSample) (δ : ℝ)
    {s t : BatchSchedule ι}
    (hle : ∀ j, scheduleCompletion sample δ s j ≤ scheduleCompletion sample δ t j) :
    totalPatientTAT sample δ s ≤ totalPatientTAT sample δ t := by
  rw [totalPatientTAT_eq_sum_completion_sub, totalPatientTAT_eq_sum_completion_sub]
  linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle j]

/-- `maxPatientTAT` is monotone nondecreasing in sample completion times. -/
theorem maxPatientTAT_mono_completion [Fintype ι] [Nonempty ι] (sample : ι → LabSample) (δ : ℝ)
    {s t : BatchSchedule ι}
    (hle : ∀ j, scheduleCompletion sample δ s j ≤ scheduleCompletion sample δ t j) :
    maxPatientTAT sample δ s ≤ maxPatientTAT sample δ t := by
  rw [maxPatientTAT_le_iff]
  intro j
  refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT sample δ t j)
  simp only [schedulePatientTAT_apply, LabSample.patientTAT_apply]
  linarith [hle j]

/-- Exactness of multi-solution three-stage hierarchical optimization (`L925`): when stage
objectives `obj₁, obj₂` are monotone in sample completions (e.g., `totalPatientTAT` or
`maxPatientTAT`), every stage-3 optimal schedule `s₃Opt` returned by Algorithm 1 is globally
feasible on `ι`, retains stage-1 and stage-2 optimality on its projections, and is lexicographically
optimal on `(obj₁, obj₂, obj₃)` over all feasible schedules on `ι`. -/
theorem hierarchical_three_stage_exactness [Fintype ι]
    (sample : ι → LabSample) (spec : CentrifugeSpec)
    (obj₁ : BatchSchedule {j : ι // isVitalStage sample j} → ℝ)
    (obj₂ : BatchSchedule {j : ι // isStatimStage sample j} → ℝ)
    (obj₃ : BatchSchedule ι → ℝ)
    (hmono₁ : ∀ a b,
      (∀ j, scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime a j ≤
        scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime b j) → obj₁ a ≤ obj₁ b)
    (hmono₂ : ∀ a b,
      (∀ j, scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime a j ≤
        scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime b j) → obj₂ a ≤ obj₂ b)
    {s₃Opt : BatchSchedule ι} (hs₃Opt : IsStage3Optimal sample spec obj₁ obj₂ obj₃ s₃Opt) :
    IsSampleScheduleFeasible sample spec s₃Opt ∧
      IsStage1Optimal sample spec obj₁ (restrictFullSchedule s₃Opt) ∧
      IsStage2Optimal sample spec obj₁ obj₂ (restrictFullSchedule s₃Opt) ∧
      ∀ t : BatchSchedule ι, IsSampleScheduleFeasible sample spec t →
        obj₁ (restrictFullSchedule s₃Opt) ≤ obj₁ (restrictFullSchedule t) ∧
        (obj₁ (restrictFullSchedule t) ≤ obj₁ (restrictFullSchedule s₃Opt) →
          obj₂ (restrictFullSchedule s₃Opt) ≤ obj₂ (restrictFullSchedule t)) ∧
        (obj₁ (restrictFullSchedule t) ≤ obj₁ (restrictFullSchedule s₃Opt) →
          obj₂ (restrictFullSchedule t) ≤ obj₂ (restrictFullSchedule s₃Opt) →
          obj₃ s₃Opt ≤ obj₃ t) := by
  rcases hs₃Opt with ⟨⟨s₂, hs₂, hs₃_feas, hs₃_ext⟩, hs₃_opt⟩
  rcases hs₂ with ⟨⟨s₁, hs₁, _, hs₂_ext⟩, hs₂_opt⟩
  have hr₁_feas : IsSampleScheduleFeasible (fun j : {j : ι // isVitalStage sample j} ↦ sample j.1)
      spec (restrictFullSchedule s₃Opt) := isSampleScheduleFeasible_restrictFullSchedule hs₃_feas
  have hr₂_feas : IsSampleScheduleFeasible (fun j : {j : ι // isStatimStage sample j} ↦ sample j.1)
      spec (restrictFullSchedule s₃Opt) := isSampleScheduleFeasible_restrictFullSchedule hs₃_feas
  have hC₁_le : ∀ j : {j : ι // isVitalStage sample j},
      scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime (restrictFullSchedule s₃Opt) j ≤
        scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime s₁ j := fun j ↦ by
    have h1 : scheduleCompletion sample spec.cycleTime s₃Opt j.1 ≤
        scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime s₂
          ⟨j.1, isVitalStage_imp_isStatimStage sample j.1 j.2⟩ :=
      hs₃_ext ⟨j.1, isVitalStage_imp_isStatimStage sample j.1 j.2⟩
    exact h1.trans (hs₂_ext j)
  have hC₂_le : ∀ j : {j : ι // isStatimStage sample j},
      scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime (restrictFullSchedule s₃Opt) j ≤
        scheduleCompletion (fun k ↦ sample k.1) spec.cycleTime s₂ j := fun j ↦ hs₃_ext j
  have hr₁_opt : IsStage1Optimal sample spec obj₁ (restrictFullSchedule s₃Opt) :=
    ⟨hr₁_feas, fun t₁ ht₁ ↦ (hmono₁ _ _ hC₁_le).trans (hs₁.2 t₁ ht₁)⟩
  have hr₂_ext_s₁ : IsHierarchicalExtensionFeasible sample spec
      (isVitalStage_imp_isStatimStage sample)
      (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime s₁)
      (restrictFullSchedule s₃Opt) := ⟨hr₂_feas, hC₁_le⟩
  have hr₂_opt : IsStage2Optimal sample spec obj₁ obj₂ (restrictFullSchedule s₃Opt) :=
    ⟨⟨s₁, hs₁, hr₂_ext_s₁⟩, fun u₁ u₂ hu₁ hu₂ ↦ (hmono₂ _ _ hC₂_le).trans (hs₂_opt u₁ u₂ hu₁ hu₂)⟩
  refine ⟨hs₃_feas, hr₁_opt, hr₂_opt, fun t ht ↦ ?_⟩
  have ht₁_feas := isSampleScheduleFeasible_restrictFullSchedule (P := isVitalStage sample) ht
  have ht₂_feas := isSampleScheduleFeasible_restrictFullSchedule (P := isStatimStage sample) ht
  have h1 : obj₁ (restrictFullSchedule s₃Opt) ≤ obj₁ (restrictFullSchedule t) :=
    hr₁_opt.2 _ ht₁_feas
  refine ⟨h1, fun h1' ↦ ?_, fun h1' h2' ↦ ?_⟩
  · have ht₁_opt : IsStage1Optimal sample spec obj₁ (restrictFullSchedule t) :=
      ⟨ht₁_feas, fun u₁ hu₁ ↦ h1'.trans (hr₁_opt.2 u₁ hu₁)⟩
    have ht₂_ext : IsHierarchicalExtensionFeasible sample spec
        (isVitalStage_imp_isStatimStage sample)
        (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime (restrictFullSchedule t))
        (restrictFullSchedule t) := ⟨ht₂_feas, fun _ ↦ le_rfl⟩
    exact hr₂_opt.2 _ _ ht₁_opt ht₂_ext
  · have ht₁_opt : IsStage1Optimal sample spec obj₁ (restrictFullSchedule t) :=
      ⟨ht₁_feas, fun u₁ hu₁ ↦ h1'.trans (hr₁_opt.2 u₁ hu₁)⟩
    have ht₂_ext : IsHierarchicalExtensionFeasible sample spec
        (isVitalStage_imp_isStatimStage sample)
        (scheduleCompletion (fun j ↦ sample j.1) spec.cycleTime (restrictFullSchedule t))
        (restrictFullSchedule t) := ⟨ht₂_feas, fun _ ↦ le_rfl⟩
    have ht₂_opt : IsStage2Optimal sample spec obj₁ obj₂ (restrictFullSchedule t) :=
      ⟨⟨restrictFullSchedule t, ht₁_opt, ht₂_ext⟩,
        fun u₁ u₂ hu₁ hu₂ ↦ h2'.trans (hr₂_opt.2 u₁ u₂ hu₁ hu₂)⟩
    exact hs₃_opt _ t ht₂_opt ht (fun _ ↦ le_rfl)

end HierarchicalSchema

/-! ### Appendix A.3 numerical example (Table 6, Figure A.1) -/

section FullInfoExample

/-- Six-sample numerical instance from Appendix A.3 (Table 6, `L1599–1629`), with
times converted from minutes to seconds (`r`, `τ`, `p = 300` s = `5` min). -/
def table6Sample : Fin 6 → LabSample
  | 0 => { regTime := 0, transportTime := 150, procTime := 300, priority := .vital, ward := 0 }
  | 1 => { regTime := 0, transportTime := 600, procTime := 300, priority := .vital, ward := 1 }
  | 2 => { regTime := 0, transportTime := 1020, procTime := 300, priority := .statim, ward := 2 }
  | 3 => { regTime := 900, transportTime := 1020, procTime := 300, priority := .statim, ward := 3 }
  | 4 => { regTime := 1020, transportTime := 1080, procTime := 300, priority := .statim, ward := 4 }
  | 5 => { regTime := 0, transportTime := 2400, procTime := 300, priority := .routine, ward := 5 }

lemma table6Sample_eq (j : Fin 6) :
    table6Sample j =
      match j with
      | 0 => ⟨0, 150, 300, .vital, 0⟩ | 1 => ⟨0, 600, 300, .vital, 1⟩
      | 2 => ⟨0, 1020, 300, .statim, 2⟩ | 3 => ⟨900, 1020, 300, .statim, 3⟩
      | 4 => ⟨1020, 1080, 300, .statim, 4⟩ | 5 => ⟨0, 2400, 300, .routine, 5⟩ := by
  fin_cases j <;> rfl

/-- Every sample in `table6Sample` satisfies `IsSampleTimingRegular`. -/
lemma isSampleTimingRegular_table6Sample (j : Fin 6) : IsSampleTimingRegular (table6Sample j) := by
  fin_cases j <;> simp [table6Sample, isSampleTimingRegular_iff]

/-- Solution 1 from Table 6 and Figure A.1: four batches starting at
`2.5, 17.5, 35, 50` min (`150, 1050, 2100, 3000` s) with grouping `{0}`, `{1,2}`, `{3,4}`, `{5}`. -/
def table6Sol1 : BatchSchedule (Fin 6) where
  numBatches := 4
  start := fun b ↦ match b with | 0 => 150 | 1 => 1050 | 2 => 2100 | 3 => 3000
  assign := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3

lemma table6Sol1_jobStart_eq (j : Fin 6) :
    table6Sol1.jobStart j =
      match j with | 0 => 150 | 1 => 1050 | 2 => 1050 | 3 => 2100 | 4 => 2100 | 5 => 3000 := by
  fin_cases j <;> rfl

/-- Solution 2 from Table 6 and Figure A.1: three batches starting at
`10, 25, 40` min (`600, 1500, 2400` s) with grouping `{0,1}`, `{2}`, `{3,4,5}`. -/
def table6Sol2 : BatchSchedule (Fin 6) where
  numBatches := 3
  start := fun b ↦ match b with | 0 => 600 | 1 => 1500 | 2 => 2400
  assign := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2

lemma table6Sol2_jobStart_eq (j : Fin 6) :
    table6Sol2.jobStart j =
      match j with | 0 => 600 | 1 => 600 | 2 => 1500 | 3 => 2400 | 4 => 2400 | 5 => 2400 := by
  fin_cases j <;> rfl

/-- Both `table6Sol1` and `table6Sol2` are sample-schedule feasible under `dxA5000Spec`. -/
theorem table6Sol1_sol2_feasible :
    IsSampleScheduleFeasible table6Sample dxA5000Spec table6Sol1 ∧
      IsSampleScheduleFeasible table6Sample dxA5000Spec table6Sol2 := by
  constructor <;> rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff]
  · refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        (try contradiction) <;>
        (simp only [table6Sol1, dxA5000Spec_cycleTime]; norm_num)
    · fin_cases j <;>
        (simp only [table6Sample, table6Sol1, LabSample.arrival_apply,
          BatchSchedule.jobStart_apply]; norm_num)
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      exact (Finset.card_le_univ _).trans (by decide)
  · refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        (try contradiction) <;>
        (simp only [table6Sol2, dxA5000Spec_cycleTime]; norm_num)
    · fin_cases j <;>
        (simp only [table6Sample, table6Sol2, LabSample.arrival_apply,
          BatchSchedule.jobStart_apply]; norm_num)
    · rw [BatchSchedule.batchLoad_def, dxA5000Spec_capacity]
      exact (Finset.card_le_univ _).trans (by decide)

private lemma vital_univ_eq_pair :
    (Finset.univ : Finset {j : Fin 6 // isVitalStage table6Sample j}) =
      {⟨0, by simp [isVitalStage, table6Sample]⟩,
       ⟨1, by simp [isVitalStage, table6Sample]⟩} := by
  ext ⟨j, hj⟩
  fin_cases j <;> simp <;> simp [isVitalStage, table6Sample] at hj

private lemma table6_vital_lower_bound
    (t : BatchSchedule {j : Fin 6 // isVitalStage table6Sample j})
    (ht : IsSampleScheduleFeasible (fun j ↦ table6Sample j.1) dxA5000Spec t) :
    3600 ≤ totalPatientTAT (fun j ↦ table6Sample j.1) 900 t := by
  let v0 : {j : Fin 6 // isVitalStage table6Sample j} := ⟨0, by simp [isVitalStage, table6Sample]⟩
  let v1 : {j : Fin 6 // isVitalStage table6Sample j} := ⟨1, by simp [isVitalStage, table6Sample]⟩
  have hne : v0 ≠ v1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have hsum : totalPatientTAT (fun j ↦ table6Sample j.1) 900 t =
      schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t v0 +
        schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t v1 := by
    rw [totalPatientTAT_def, vital_univ_eq_pair, Finset.sum_pair hne]
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at ht
  have ha0 : 150 ≤ t.jobStart v0 := by
    have h0 := ht.2.1 v0
    simp only [v0, table6Sample, LabSample.arrival_apply] at h0; norm_num at h0; exact h0
  have ha1 : 600 ≤ t.jobStart v1 := by
    have h1 := ht.2.1 v1
    simp only [v1, table6Sample, LabSample.arrival_apply] at h1; norm_num at h1; exact h1
  have hc0 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t v0 = t.jobStart v0 + 1200 := by
    simp only [v0, schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]; ring
  have hc1 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t v1 = t.jobStart v1 + 1200 := by
    simp only [v1, schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]; ring
  rw [hsum, hc0, hc1]
  by_cases heq : t.assign v0 = t.assign v1
  · have hs : t.jobStart v0 = t.jobStart v1 := by simp [BatchSchedule.jobStart_apply, heq]
    linarith
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hs : t.jobStart v0 + 900 ≤ t.jobStart v1 := by
        rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
        exact ht.1 _ _ hlt
      linarith
    · have hs : t.jobStart v1 + 900 ≤ t.jobStart v0 := by
        rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
        exact ht.1 _ _ hgt
      linarith

/-- Exact Stage-1 (`vital`) values and global optimality of both `table6Sol1` and `table6Sol2`
(`sum TAT = 3600` s = `60` min), together with offline MILP optimality certificates. -/
theorem table6_vital_both_optimal :
    let vitalObj := totalPatientTAT (fun j : {j : Fin 6 // isVitalStage table6Sample j} ↦
      table6Sample j.1) 900
    vitalObj (restrictFullSchedule table6Sol1) = 3600 ∧
      vitalObj (restrictFullSchedule table6Sol2) = 3600 ∧
      IsStage1Optimal table6Sample dxA5000Spec vitalObj (restrictFullSchedule table6Sol1) ∧
      IsStage1Optimal table6Sample dxA5000Spec vitalObj (restrictFullSchedule table6Sol2) ∧
      (Fintype.card {j : Fin 6 // isVitalStage table6Sample j} = 2 ∧
        ∃ (M₀ : ℝ)
          (v₁ : OfflineMILPVars {j : Fin 6 // isVitalStage table6Sample j}
            (Fintype.card {j : Fin 6 // isVitalStage table6Sample j})),
          IsOfflineMILPFeasible (fun j ↦ table6Sample j.1) dxA5000Spec M₀ v₁ ∧
          offlineMILPObjective v₁ = 3600) := by
  intro vitalObj
  let v0 : {j : Fin 6 // isVitalStage table6Sample j} := ⟨0, by simp [isVitalStage, table6Sample]⟩
  let v1 : {j : Fin 6 // isVitalStage table6Sample j} := ⟨1, by simp [isVitalStage, table6Sample]⟩
  have hne : v0 ≠ v1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have hv1_val : vitalObj (restrictFullSchedule table6Sol1) = 3600 := by
    dsimp [vitalObj]
    rw [totalPatientTAT_def, vital_univ_eq_pair, Finset.sum_pair hne]
    simp [restrictFullSchedule, table6Sol1, table6Sample, schedulePatientTAT_apply,
      scheduleCompletion_apply, BatchSchedule.jobStart_apply]
    norm_num
  have hv2_val : vitalObj (restrictFullSchedule table6Sol2) = 3600 := by
    dsimp [vitalObj]
    rw [totalPatientTAT_def, vital_univ_eq_pair, Finset.sum_pair hne]
    simp [restrictFullSchedule, table6Sol2, table6Sample, schedulePatientTAT_apply,
      scheduleCompletion_apply, BatchSchedule.jobStart_apply]
    norm_num
  have hf1 : IsSampleScheduleFeasible (fun j ↦ table6Sample j.1) dxA5000Spec
      (restrictFullSchedule table6Sol1) :=
    isSampleScheduleFeasible_restrictFullSchedule (P := isVitalStage table6Sample)
      table6Sol1_sol2_feasible.1
  have hf2 : IsSampleScheduleFeasible (fun j ↦ table6Sample j.1) dxA5000Spec
      (restrictFullSchedule table6Sol2) :=
    isSampleScheduleFeasible_restrictFullSchedule (P := isVitalStage table6Sample)
      table6Sol1_sol2_feasible.2
  have ho1 : IsStage1Optimal table6Sample dxA5000Spec vitalObj (restrictFullSchedule table6Sol1) :=
    ⟨hf1, fun t ht ↦ hv1_val.symm ▸ table6_vital_lower_bound t ht⟩
  have ho2 : IsStage1Optimal table6Sample dxA5000Spec vitalObj (restrictFullSchedule table6Sol2) :=
    ⟨hf2, fun t ht ↦ hv2_val.symm ▸ table6_vital_lower_bound t ht⟩
  refine ⟨hv1_val, hv2_val, ho1, ho2, ?_⟩
  obtain ⟨_, M₀, _, _, _, _, hM⟩ :=
    hf1.toOfflineMILPVars (by rw [dxA5000Spec_cycleTime]; norm_num)
  obtain ⟨v₁, hvm, hvobj⟩ := hM M₀ le_rfl
  have hcard : Fintype.card {j : Fin 6 // isVitalStage table6Sample j} = 2 := by
    rw [← Finset.card_univ, vital_univ_eq_pair, Finset.card_pair hne]
  have hreg_sum :
      ∑ j : {j : Fin 6 // isVitalStage table6Sample j}, (table6Sample j.1).regTime = 0 := by
    rw [vital_univ_eq_pair, Finset.sum_pair hne]
    dsimp only [v0, v1]
    simp [table6Sample]
  have hobj_eq : offlineMILPObjective v₁ = 3600 := by
    rw [dxA5000Spec_cycleTime] at hvobj
    change offlineMILPObjective v₁ -
        ∑ j : {j : Fin 6 // isVitalStage table6Sample j}, (table6Sample j.1).regTime =
      vitalObj (restrictFullSchedule table6Sol1) at hvobj
    rw [hv1_val, hreg_sum] at hvobj
    linarith
  exact ⟨hcard, M₀, v₁, hvm, hobj_eq⟩

/-- Maximum patient TAT objective on the Table 6 `vital ∪ statim` stage-2 subset (`Fin 6` subtype).
-/
noncomputable def table6StatimMaxTAT
    (t : BatchSchedule {j : Fin 6 // isStatimStage table6Sample j}) : ℝ :=
  @maxPatientTAT _ _ ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩
    (fun j ↦ table6Sample j.1) 900 t

private lemma table6StatimMaxTAT_le_iff
    (t : BatchSchedule {j : Fin 6 // isStatimStage table6Sample j}) (c : ℝ) :
    table6StatimMaxTAT t ≤ c ↔
      ∀ j : {j : Fin 6 // isStatimStage table6Sample j},
        schedulePatientTAT (fun k ↦ table6Sample k.1) 900 t j ≤ c := by
  dsimp only [table6StatimMaxTAT]
  exact @maxPatientTAT_le_iff {j : Fin 6 // isStatimStage table6Sample j} _
    ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900 t c

private lemma table6_statim_sol1_val :
    table6StatimMaxTAT (restrictFullSchedule table6Sol1) = 2400 := by
  apply le_antisymm
  · rw [table6StatimMaxTAT_le_iff]
    intro ⟨j, hj⟩
    fin_cases j <;>
      (try contradiction) <;>
      (simp [restrictFullSchedule, table6Sol1, table6Sample, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]; norm_num)
  · let s3 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨3, by simp [isStatimStage, table6Sample]⟩
    have hle : schedulePatientTAT (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol1) s3 ≤
        table6StatimMaxTAT (restrictFullSchedule table6Sol1) :=
      @schedulePatientTAT_le_maxPatientTAT _ _
        ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol1) s3
    have hs3 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol1) s3 = 2400 := by
      simp [s3, restrictFullSchedule, table6Sol1, table6Sample, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
    linarith

private lemma table6_statim_lower_bound
    (t : BatchSchedule {j : Fin 6 // isStatimStage table6Sample j})
    (ht : IsSampleScheduleFeasible (fun j ↦ table6Sample j.1) dxA5000Spec t) :
    2400 ≤ table6StatimMaxTAT t := by
  let s3 : {j : Fin 6 // isStatimStage table6Sample j} :=
    ⟨3, by simp [isStatimStage, table6Sample]⟩
  let s4 : {j : Fin 6 // isStatimStage table6Sample j} :=
    ⟨4, by simp [isStatimStage, table6Sample]⟩
  rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at ht
  have ha3 : 1920 ≤ t.jobStart s3 := by
    have h3 := ht.2.1 s3
    dsimp only [s3] at h3 ⊢
    simp only [table6Sample, LabSample.arrival_apply] at h3
    norm_num at h3
    exact h3
  have ha4 : 2100 ≤ t.jobStart s4 := by
    have h4 := ht.2.1 s4
    dsimp only [s4] at h4 ⊢
    simp only [table6Sample, LabSample.arrival_apply] at h4
    norm_num at h4
    exact h4
  have hl3 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t s3 ≤ table6StatimMaxTAT t :=
    @schedulePatientTAT_le_maxPatientTAT _ _
      ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900 t s3
  have hl4 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t s4 ≤ table6StatimMaxTAT t :=
    @schedulePatientTAT_le_maxPatientTAT _ _
      ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900 t s4
  have ht3 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t s3 = t.jobStart s3 + 300 := by
    dsimp only [s3]
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]
    ring
  have ht4 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900 t s4 = t.jobStart s4 + 180 := by
    dsimp only [s4]
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]
    ring
  by_cases hlt : t.jobStart s3 < 2100
  · have hne : t.assign s3 ≠ t.assign s4 := fun h ↦ by
      have hs : t.jobStart s3 = t.jobStart s4 := by simp [BatchSchedule.jobStart_apply, h]
      linarith
    rcases lt_or_gt_of_ne hne with h34 | h43
    · have hs : t.jobStart s3 + 900 ≤ t.jobStart s4 := by
        rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
        exact ht.1 _ _ h34
      linarith
    · have hs : t.jobStart s4 + 900 ≤ t.jobStart s3 := by
        rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
        exact ht.1 _ _ h43
      linarith
  · have hge : 2100 ≤ t.jobStart s3 := not_lt.mp hlt
    linarith

private lemma table6_sol2_statim_val :
    table6StatimMaxTAT (restrictFullSchedule table6Sol2) = 2700 := by
  apply le_antisymm
  · rw [table6StatimMaxTAT_le_iff]
    intro ⟨j, hj⟩
    fin_cases j <;>
      (try contradiction) <;>
      (simp [restrictFullSchedule, table6Sol2, table6Sample, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]; norm_num)
  · let s2 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨2, by simp [isStatimStage, table6Sample]⟩
    have hle : schedulePatientTAT (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol2) s2 ≤
        table6StatimMaxTAT (restrictFullSchedule table6Sol2) :=
      @schedulePatientTAT_le_maxPatientTAT _ _
        ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol2) s2
    have hs2 : schedulePatientTAT (fun j ↦ table6Sample j.1) 900
        (restrictFullSchedule table6Sol2) s2 = 2700 := by
      simp [s2, restrictFullSchedule, table6Sol2, table6Sample, schedulePatientTAT_apply,
        scheduleCompletion_apply, BatchSchedule.jobStart_apply]
      norm_num
    linarith

/-- Full Table 6 (Appendix A.3) Stage-2 and Stage-3 verification:
1. `table6Sol1` is globally Stage-2 optimal (`max TAT = 2400` s = `40` min) and globally Stage-3
   optimal (`IsStage3Optimal`, `max TAT = 4200` s = `70` min) under lexicographic three-stage
   hierarchical optimization (`totalPatientTAT` for vital, `maxPatientTAT` for statim/routine).
2. Conditioning on Solution 2's Stage-1 optimum (`table6Sol2` vital, `3600` s), `table6Sol2`
   achieves the tight Stage-2 bound `2700` s (`45` min) — strictly above Solution 1's `2400` s —
   while achieving `3600` s (`60` min) on Stage 3, matching the global lower bound across all
   feasible schedules and sitting strictly below Solution 1's `4200` s (`70` min). -/
theorem table6_hierarchical_solutions_verified :
    let vitalObj := totalPatientTAT (fun j : {j : Fin 6 // isVitalStage table6Sample j} ↦
      table6Sample j.1) 900
    IsStage2Optimal table6Sample dxA5000Spec vitalObj table6StatimMaxTAT
        (restrictFullSchedule table6Sol1) ∧
      IsStage3Optimal table6Sample dxA5000Spec vitalObj table6StatimMaxTAT
        (maxPatientTAT table6Sample 900) table6Sol1 ∧
      table6StatimMaxTAT (restrictFullSchedule table6Sol1) = 2400 ∧
      maxPatientTAT table6Sample 900 table6Sol1 = 4200 ∧
      table6StatimMaxTAT (restrictFullSchedule table6Sol2) = 2700 ∧
      maxPatientTAT table6Sample 900 table6Sol2 = 3600 ∧
      (∀ u₂, IsHierarchicalExtensionFeasible table6Sample dxA5000Spec
        (isVitalStage_imp_isStatimStage table6Sample)
        (scheduleCompletion (fun j ↦ table6Sample j.1) 900
          (restrictFullSchedule table6Sol2)) u₂ →
        2700 ≤ table6StatimMaxTAT u₂) ∧
      (∀ u₃, IsSampleScheduleFeasible table6Sample dxA5000Spec u₃ →
        3600 ≤ maxPatientTAT table6Sample 900 u₃) := by
  intro vitalObj
  obtain ⟨_, _, ho1, _, _⟩ := table6_vital_both_optimal
  have hf1_2 : IsSampleScheduleFeasible (fun j : {j : Fin 6 // isStatimStage table6Sample j} ↦
      table6Sample j.1) dxA5000Spec (restrictFullSchedule table6Sol1) :=
    isSampleScheduleFeasible_restrictFullSchedule (P := isStatimStage table6Sample)
      table6Sol1_sol2_feasible.1
  have hs2_sol1 : IsStage2Optimal table6Sample dxA5000Spec vitalObj table6StatimMaxTAT
      (restrictFullSchedule table6Sol1) := by
    refine ⟨⟨restrictFullSchedule table6Sol1, ho1, hf1_2, fun _ ↦ le_rfl⟩, ?_⟩
    intro _ u₂ _ hu₂
    rw [table6_statim_sol1_val]
    exact table6_statim_lower_bound u₂ hu₂.1
  have hs3_sol1_lb : ∀ v₂ v₃,
      IsStage2Optimal table6Sample dxA5000Spec vitalObj table6StatimMaxTAT v₂ →
      IsSampleScheduleFeasible table6Sample dxA5000Spec v₃ →
      (∀ j : {j : Fin 6 // isStatimStage table6Sample j},
        scheduleCompletion table6Sample 900 v₃ j.1 ≤
          scheduleCompletion (fun k ↦ table6Sample k.1) 900 v₂ j) →
      4200 ≤ maxPatientTAT table6Sample 900 v₃ := by
    intro v₂ v₃ hv₂ hv₃_feas hv₃_ext
    have hv₂_val : table6StatimMaxTAT v₂ ≤ 2400 := by
      have := hv₂.2 (restrictFullSchedule table6Sol1) (restrictFullSchedule table6Sol1) ho1
        ⟨hf1_2, fun _ ↦ le_rfl⟩
      linarith [table6_statim_sol1_val]
    let s3 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨3, by simp [isStatimStage, table6Sample]⟩
    let s4 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨4, by simp [isStatimStage, table6Sample]⟩
    have hv₂_feas := (hv₂.1.choose_spec).2.1
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hv₂_feas hv₃_feas
    have htat3 : v₂.jobStart s3 + 300 ≤ 2400 := by
      have h3 := (table6StatimMaxTAT_le_iff v₂ 2400).mp hv₂_val s3
      dsimp only [s3] at h3 ⊢
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, table6Sample] at h3
      linarith
    have htat4 : v₂.jobStart s4 + 180 ≤ 2400 := by
      have h4 := (table6StatimMaxTAT_le_iff v₂ 2400).mp hv₂_val s4
      dsimp only [s4] at h4 ⊢
      simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
        LabSample.completion_apply, table6Sample] at h4
      linarith
    have hv₂_start3 : v₂.jobStart s3 ≤ 2100 := by linarith
    have hv₂_a3 : 1920 ≤ v₂.jobStart s3 := by
      have h3 := hv₂_feas.2.1 s3
      dsimp only [s3] at h3 ⊢
      simp only [table6Sample, LabSample.arrival_apply] at h3
      norm_num at h3
      exact h3
    have hv₂_a4 : 2100 ≤ v₂.jobStart s4 := by
      have h4 := hv₂_feas.2.1 s4
      dsimp only [s4] at h4 ⊢
      simp only [table6Sample, LabSample.arrival_apply] at h4
      norm_num at h4
      exact h4
    have hv₂_assign : v₂.assign s3 = v₂.assign s4 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h34 | h43
      · have hs : v₂.jobStart s3 + 900 ≤ v₂.jobStart s4 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hv₂_feas.1 _ _ h34
        linarith
      · have hs : v₂.jobStart s4 + 900 ≤ v₂.jobStart s3 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hv₂_feas.1 _ _ h43
        linarith
    have hv₂_start4 : v₂.jobStart s4 ≤ 2100 := by
      have heq : v₂.jobStart s4 = v₂.jobStart s3 := by
        simp [BatchSchedule.jobStart_apply, hv₂_assign]
      linarith
    have hv₃_ext4 := hv₃_ext s4
    have hv₃_start4_le : v₃.jobStart 4 ≤ 2100 := by
      dsimp only [s4] at hv₃_ext4
      simp only [scheduleCompletion_apply, LabSample.completion_apply, table6Sample] at hv₃_ext4
      linarith
    have hv₃_a4 : 2100 ≤ v₃.jobStart 4 := by
      have h4 := hv₃_feas.2.1 4
      simp only [table6Sample, LabSample.arrival_apply] at h4
      norm_num at h4
      exact h4
    have hv₃_a5 : 2400 ≤ v₃.jobStart 5 := by
      have h5 := hv₃_feas.2.1 5
      simp only [table6Sample, LabSample.arrival_apply] at h5
      norm_num at h5
      exact h5
    have hv₃_ne45 : v₃.assign 4 ≠ v₃.assign 5 := fun h ↦ by
      have hs : v₃.jobStart 4 = v₃.jobStart 5 := by simp [BatchSchedule.jobStart_apply, h]
      linarith
    have hv₃_start5 : 3000 ≤ v₃.jobStart 5 := by
      rcases lt_or_gt_of_ne hv₃_ne45 with h45 | h54
      · have hs : v₃.jobStart 4 + 900 ≤ v₃.jobStart 5 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hv₃_feas.1 _ _ h45
        linarith
      · have hs : v₃.jobStart 5 + 900 ≤ v₃.jobStart 4 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hv₃_feas.1 _ _ h54
        linarith
    refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT table6Sample 900 v₃ 5)
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]
    linarith
  have hsol1_max : maxPatientTAT table6Sample 900 table6Sol1 = 4200 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      fin_cases j <;>
        (simp [table6Sol1, table6Sample, schedulePatientTAT_apply, scheduleCompletion_apply,
          BatchSchedule.jobStart_apply]; norm_num)
    · refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT table6Sample 900 table6Sol1 5)
      simp [table6Sol1, table6Sample, schedulePatientTAT_apply, scheduleCompletion_apply,
        BatchSchedule.jobStart_apply]
      norm_num
  have hsol2_max : maxPatientTAT table6Sample 900 table6Sol2 = 3600 := by
    apply le_antisymm
    · rw [maxPatientTAT_le_iff]
      intro j
      fin_cases j <;>
        (simp [table6Sol2, table6Sample, schedulePatientTAT_apply, scheduleCompletion_apply,
          BatchSchedule.jobStart_apply]; norm_num)
    · refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT table6Sample 900 table6Sol2 5)
      simp [table6Sol2, table6Sample, schedulePatientTAT_apply, scheduleCompletion_apply,
        BatchSchedule.jobStart_apply]
      norm_num
  refine ⟨hs2_sol1, ⟨⟨restrictFullSchedule table6Sol1, hs2_sol1, table6Sol1_sol2_feasible.1,
    fun _ ↦ le_rfl⟩, fun v₂ v₃ hv₂ hf₃ he₃ ↦ by
      rw [hsol1_max]; exact hs3_sol1_lb v₂ v₃ hv₂ hf₃ he₃⟩,
    table6_statim_sol1_val, hsol1_max, table6_sol2_statim_val, hsol2_max, ?_, ?_⟩
  · intro u₂ ⟨hu₂_feas, hu₂_ext⟩
    let v1 : {j : Fin 6 // isVitalStage table6Sample j} := ⟨1, by simp [isVitalStage, table6Sample]⟩
    let s1 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨1, by simp [isStatimStage, table6Sample]⟩
    let s2 : {j : Fin 6 // isStatimStage table6Sample j} :=
      ⟨2, by simp [isStatimStage, table6Sample]⟩
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hu₂_feas
    have h1_ext := hu₂_ext v1
    have h1_le : u₂.jobStart s1 ≤ 600 := by
      simp only [v1, scheduleCompletion_apply, LabSample.completion_apply, restrictFullSchedule,
        table6Sol2, table6Sample, BatchSchedule.jobStart_apply, dxA5000Spec_cycleTime] at h1_ext
      rw [BatchSchedule.jobStart_apply]; dsimp only [s1]; linarith
    have hs2_a : 1020 ≤ u₂.jobStart s2 := by
      have h2 := hu₂_feas.2.1 s2
      simp only [s2, table6Sample, LabSample.arrival_apply] at h2; norm_num at h2; exact h2
    have hne12 : u₂.assign s1 ≠ u₂.assign s2 := fun h ↦ by
      have hs : u₂.jobStart s1 = u₂.jobStart s2 := by simp [BatchSchedule.jobStart_apply, h]
      linarith
    have hs2_start : 1500 ≤ u₂.jobStart s2 := by
      rcases lt_or_gt_of_ne hne12 with h12 | h21
      · have h1_ge : 600 ≤ u₂.jobStart s1 := by
          have h1 := hu₂_feas.2.1 s1
          simp only [s1, table6Sample, LabSample.arrival_apply] at h1; norm_num at h1; exact h1
        have hs : u₂.jobStart s1 + 900 ≤ u₂.jobStart s2 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hu₂_feas.1 _ _ h12
        linarith
      · have hs : u₂.jobStart s2 + 900 ≤ u₂.jobStart s1 := by
          rw [BatchSchedule.jobStart_apply, BatchSchedule.jobStart_apply, ← dxA5000Spec_cycleTime]
          exact hu₂_feas.1 _ _ h21
        linarith
    refine le_trans ?_ (@schedulePatientTAT_le_maxPatientTAT _ _
      ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ (fun j ↦ table6Sample j.1) 900 u₂ s2)
    simp only [s2, schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]; linarith
  · intro u₃ hu₃_feas
    rw [isSampleScheduleFeasible_iff, isBatchFeasible_iff] at hu₃_feas
    have hu₃_a5 : 2400 ≤ u₃.jobStart 5 := by
      have h5 := hu₃_feas.2.1 5
      simp only [table6Sample, LabSample.arrival_apply] at h5; norm_num at h5; exact h5
    refine le_trans ?_ (schedulePatientTAT_le_maxPatientTAT table6Sample 900 u₃ 5)
    simp only [schedulePatientTAT_apply, scheduleCompletion_apply, LabSample.patientTAT_apply,
      LabSample.completion_apply, table6Sample]; linarith

/-- Instantiation of `hierarchical_three_stage_exactness` on `table6Sample`: Solution 1
(`table6Sol1`) is globally lexicographically optimal across all feasible schedules on `Fin 6` for
`(∑_{vital} TAT, max_{vital ∪ statim} TAT, max_{all} TAT)`, and `extractBatchStarts` recovers
both solutions' sorted centrifuge start times (`150, 1050, 2100, 3000` and `600, 1500, 2400`). -/
theorem table6Sol1_lexicographically_optimal :
    let vitalObj := totalPatientTAT (fun j : {j : Fin 6 // isVitalStage table6Sample j} ↦
      table6Sample j.1) 900
    (∀ t : BatchSchedule (Fin 6), IsSampleScheduleFeasible table6Sample dxA5000Spec t →
      vitalObj (restrictFullSchedule table6Sol1) ≤ vitalObj (restrictFullSchedule t) ∧
      (vitalObj (restrictFullSchedule t) ≤ vitalObj (restrictFullSchedule table6Sol1) →
        table6StatimMaxTAT (restrictFullSchedule table6Sol1) ≤
          table6StatimMaxTAT (restrictFullSchedule t)) ∧
      (vitalObj (restrictFullSchedule t) ≤ vitalObj (restrictFullSchedule table6Sol1) →
        table6StatimMaxTAT (restrictFullSchedule t) ≤
          table6StatimMaxTAT (restrictFullSchedule table6Sol1) →
        maxPatientTAT table6Sample 900 table6Sol1 ≤ maxPatientTAT table6Sample 900 t)) ∧
    (∀ t : ℝ, t ∈ extractBatchStarts table6Sample 900
        (scheduleCompletion table6Sample 900 table6Sol1) (List.finRange 6) ↔
        t = 150 ∨ t = 1050 ∨ t = 2100 ∨ t = 3000) ∧
    (∀ t : ℝ, t ∈ extractBatchStarts table6Sample 900
        (scheduleCompletion table6Sample 900 table6Sol2) (List.finRange 6) ↔
        t = 600 ∨ t = 1500 ∨ t = 2400) := by
  intro vitalObj
  have hs3 := table6_hierarchical_solutions_verified.2.1
  have hex := hierarchical_three_stage_exactness table6Sample dxA5000Spec vitalObj
    table6StatimMaxTAT (maxPatientTAT table6Sample 900)
    (fun _ _ h ↦ totalPatientTAT_mono_completion _ 900 h)
    (fun _ _ h ↦ @maxPatientTAT_mono_completion _ _
      ⟨⟨0, by simp [isStatimStage, table6Sample]⟩⟩ _ 900 _ _ h)
    hs3
  refine ⟨hex.2.2.2, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [mem_extractBatchStarts_iff]
    constructor
    · rintro ⟨j, _, rfl⟩
      fin_cases j <;> simp [table6Sol1, BatchSchedule.jobStart_apply]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp [table6Sol1, BatchSchedule.jobStart_apply]⟩
      · exact ⟨1, by simp, by simp [table6Sol1, BatchSchedule.jobStart_apply]⟩
      · exact ⟨3, by simp, by simp [table6Sol1, BatchSchedule.jobStart_apply]⟩
      · exact ⟨5, by simp, by simp [table6Sol1, BatchSchedule.jobStart_apply]⟩
  · rw [mem_extractBatchStarts_iff]
    constructor
    · rintro ⟨j, _, rfl⟩
      fin_cases j <;> simp [table6Sol2, BatchSchedule.jobStart_apply]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp [table6Sol2, BatchSchedule.jobStart_apply]⟩
      · exact ⟨2, by simp, by simp [table6Sol2, BatchSchedule.jobStart_apply]⟩
      · exact ⟨3, by simp, by simp [table6Sol2, BatchSchedule.jobStart_apply]⟩

end FullInfoExample

end Papers.arxiv_2512_06820
