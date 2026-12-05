module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aflatoun Amouzandeh, Klaus Jansen, Lis
   Pirotton, Rob van Stee, Corinna Wambsganz, "Minimizing the Weighted Makespan with Restarts on
   a Single Machine", arXiv:2510.09589, https://arxiv.org/abs/2510.09589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online Single-Machine Weighted Makespan Scheduling with Restarts

Core definitions for the scheduling problems `1 | r_j, online, restart | W C_max` and
`1 | r_j, online, p_j = 1, restart | W C_max` studied in Amouzandeh et al. (`arXiv:2510.09589`).

## Main definitions

* `Papers.arxiv_2510_09589.Job`: a single job with release time `r_j ≥ 0`, processing time
  `p_j ≥ 0`, and positive weight `w_j > 0`.
* `Papers.arxiv_2510_09589.Instance`: a nonempty finite family of jobs indexed by `Fin n`.
* `Papers.arxiv_2510_09589.Schedule`: a valid single-machine schedule with restarts, represented
  as a chronological list of machine runs in which every job completes exactly once.
* `Papers.arxiv_2510_09589.opt`: the optimal offline weighted makespan `W C_max`, achieved over
  all permutations of the job set.
* `Papers.arxiv_2510_09589.OnlineAlgorithm` and
  `Papers.arxiv_2510_09589.OnlineUnitAlgorithm`: deterministic online algorithms satisfying
  strict-past causality on every prefix `[0, T)`.
* `Papers.arxiv_2510_09589.IsCompetitive`, `Papers.arxiv_2510_09589.IsUnitCompetitive`,
  `Papers.arxiv_2510_09589.competitiveRatio`, and
  `Papers.arxiv_2510_09589.unitCompetitiveRatio`.
-/

public section

namespace Papers.arxiv_2510_09589

/-- A job for single-machine weighted makespan scheduling with release times and restarts. -/
@[ext]
structure Job where
  /-- Release (arrival) time `r_j ≥ 0`. -/
  release : ℝ
  /-- Processing time `p_j ≥ 0`. -/
  processing : ℝ
  /-- Positive weight `w_j > 0`. -/
  weight : ℝ
  /-- Release times are nonnegative. -/
  release_nonneg : 0 ≤ release
  /-- Processing times are nonnegative (zero-length jobs are permitted in the general model). -/
  processing_nonneg : 0 ≤ processing
  /-- Weights are strictly positive. -/
  weight_pos : 0 < weight

/-- A nonempty finite scheduling instance of `n` jobs. -/
@[ext]
structure Instance where
  /-- Number of jobs in the instance. -/
  n : ℕ
  /-- Every instance has at least one job. -/
  nonempty : 0 < n
  /-- The indexed family of jobs. -/
  jobs : Fin n → Job

namespace Instance

/-- Every job in the instance has unit processing time `p_j = 1`. -/
def IsUnit (I : Instance) : Prop :=
  ∀ j : Fin I.n, (I.jobs j).processing = 1

/-- Characterization of `Instance.IsUnit`. -/
theorem isUnit_iff (I : Instance) :
    I.IsUnit ↔ ∀ j : Fin I.n, (I.jobs j).processing = 1 :=
  Iff.rfl

/-- Applying `I.IsUnit` to a job yields processing time `1`. -/
theorem IsUnit.processing_eq {I : Instance} (hI : I.IsUnit) (j : Fin I.n) :
    (I.jobs j).processing = 1 :=
  hI j

/-- Witness that `Fin I.n` is nonempty. -/
theorem fin_nonempty (I : Instance) : Nonempty (Fin I.n) :=
  ⟨⟨0, I.nonempty⟩⟩

/-- Scaling all job weights by a positive constant `α > 0`. -/
abbrev scaleWeights (I : Instance) (α : ℝ) (hα : 0 < α) : Instance where
  n := I.n
  nonempty := I.nonempty
  jobs j :=
    { release := (I.jobs j).release
      processing := (I.jobs j).processing
      weight := α * (I.jobs j).weight
      release_nonneg := (I.jobs j).release_nonneg
      processing_nonneg := (I.jobs j).processing_nonneg
      weight_pos := mul_pos hα (I.jobs j).weight_pos }

/-- Scaling weights preserves the number of jobs. -/
theorem scaleWeights_n (I : Instance) (α : ℝ) (hα : 0 < α) :
    (I.scaleWeights α hα).n = I.n := by rfl

/-- Release time after scaling weights is unchanged. -/
theorem scaleWeights_release (I : Instance) (α : ℝ) (hα : 0 < α) (j : Fin I.n) :
    ((I.scaleWeights α hα).jobs j).release = (I.jobs j).release := by rfl

/-- Processing time after scaling weights is unchanged. -/
theorem scaleWeights_processing (I : Instance) (α : ℝ) (hα : 0 < α) (j : Fin I.n) :
    ((I.scaleWeights α hα).jobs j).processing = (I.jobs j).processing := by rfl

/-- Weight after scaling weights is multiplied by `α`. -/
theorem scaleWeights_weight (I : Instance) (α : ℝ) (hα : 0 < α) (j : Fin I.n) :
    ((I.scaleWeights α hα).jobs j).weight = α * (I.jobs j).weight := by rfl

/-- Scaling weights preserves the unit-processing-time property. -/
theorem isUnit_scaleWeights {I : Instance} (hI : I.IsUnit) (α : ℝ) (hα : 0 < α) :
    (I.scaleWeights α hα).IsUnit :=
  hI

/-- Order-preserving embedding `Fin (I.n - 1) ↪ Fin I.n` skipping job `q`. -/
def deleteEmbed (I : Instance) (hn : 1 < I.n) (q : Fin I.n) : Fin (I.n - 1) ↪ Fin I.n where
  toFun j :=
    ((q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove j).cast (by omega : (I.n - 1) + 1 = I.n)
  inj' a b hab := by
    have h1 : (q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove a =
        (q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove b := by
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    exact Fin.succAbove_right_injective h1

/-- `deleteEmbed` is strictly monotone in the job index. -/
theorem deleteEmbed_strictMono (I : Instance) (hn : 1 < I.n) (q : Fin I.n) :
    StrictMono (I.deleteEmbed hn q) := by
  intro a b hab
  change (((q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove a).val) <
    (((q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove b).val)
  exact Fin.succAbove_lt_succAbove_iff.mpr hab

/-- `deleteEmbed` never hits the deleted job `q`. -/
theorem deleteEmbed_ne (I : Instance) (hn : 1 < I.n) (q : Fin I.n) (j : Fin (I.n - 1)) :
    I.deleteEmbed hn q j ≠ q := by
  intro h
  have h1 : (q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove j =
      q.cast (by omega : I.n = (I.n - 1) + 1) :=
    Fin.ext (congrArg (Fin.val : Fin I.n → ℕ) h)
  exact Fin.succAbove_ne _ _ h1

/-- Deleting a single job `q` from an instance with at least two jobs. -/
abbrev deleteJob (I : Instance) (hn : 1 < I.n) (q : Fin I.n) : Instance where
  n := I.n - 1
  nonempty := Nat.sub_pos_of_lt hn
  jobs j := I.jobs (I.deleteEmbed hn q j)

/-- Deleting a job reduces the job count by `1`. -/
theorem deleteJob_n (I : Instance) (hn : 1 < I.n) (q : Fin I.n) :
    (I.deleteJob hn q).n = I.n - 1 := by rfl

/-- The `j`-th job of `I.deleteJob hn q` is `I.jobs (I.deleteEmbed hn q j)`. -/
theorem deleteJob_jobs (I : Instance) (hn : 1 < I.n) (q : Fin I.n) (j : Fin (I.n - 1)) :
    (I.deleteJob hn q).jobs j = I.jobs (I.deleteEmbed hn q j) := by rfl

/-- Every job `x ≠ q` lies in the image of `I.deleteEmbed hn q`. -/
theorem exists_deleteEmbed_eq (I : Instance) (hn : 1 < I.n) (q : Fin I.n) {x : Fin I.n}
    (hx : x ≠ q) : ∃ j : Fin (I.n - 1), I.deleteEmbed hn q j = x := by
  have hne' : x.cast (by omega : I.n = (I.n - 1) + 1) ≠
      q.cast (by omega : I.n = (I.n - 1) + 1) := by
    intro h; exact hx (Fin.ext (congrArg (Fin.val : Fin ((I.n - 1) + 1) → ℕ) h))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
  refine ⟨j, Fin.ext ?_⟩
  change ((q.cast (by omega : I.n = (I.n - 1) + 1)).succAbove j).val = x.val
  rw [hj]; rfl

/-- Deleting a job preserves the unit-processing-time property. -/
theorem isUnit_deleteJob {I : Instance} (hI : I.IsUnit) (hn : 1 < I.n) (q : Fin I.n) :
    (I.deleteJob hn q).IsUnit := fun _ ↦ hI _

end Instance

/-- A single uninterrupted machine execution interval (either interrupted or completing) for a job
in instance `I`. -/
@[ext]
structure Run (I : Instance) where
  /-- The job being executed. -/
  job : Fin I.n
  /-- Start time of this execution attempt. -/
  start : ℝ
  /-- End time of this execution attempt (either interruption or completion). -/
  stop : ℝ
  /-- Whether this attempt completes the job. -/
  completed : Bool
  /-- Execution cannot begin before the job's release time. -/
  release_le_start : (I.jobs job).release ≤ start
  /-- The run has nonnegative duration. -/
  start_le_stop : start ≤ stop
  /-- The run cannot exceed the job's processing time. -/
  stop_le_start_add : stop ≤ start + (I.jobs job).processing
  /-- A completing run executes for the full processing time. -/
  stop_eq_of_completed : completed = true → stop = start + (I.jobs job).processing
  /-- An interrupted run stops strictly before completion. -/
  stop_lt_of_interrupted : completed = false → stop < start + (I.jobs job).processing

namespace Run

/-- The start time of any run is nonnegative. -/
theorem start_nonneg {I : Instance} (r : Run I) : 0 ≤ r.start :=
  le_trans (I.jobs r.job).release_nonneg r.release_le_start

/-- The stop time of any run is nonnegative. -/
theorem stop_nonneg {I : Instance} (r : Run I) : 0 ≤ r.stop :=
  le_trans r.start_nonneg r.start_le_stop

/-- For a unit-sized job, a completing run ends at `start + 1`. -/
theorem stop_eq_start_add_one {I : Instance} (hI : I.IsUnit) {r : Run I}
    (hc : r.completed = true) : r.stop = r.start + 1 := by
  rw [r.stop_eq_of_completed hc, hI r.job]

end Run

/-- A valid single-machine schedule with restarts for instance `I`: a chronological sequence of
non-overlapping runs in which every job completes exactly once. -/
@[ext]
structure Schedule (I : Instance) where
  /-- Chronological list of machine runs (both interrupted attempts and completing runs). -/
  runs : List (Run I)
  /-- Consecutive runs do not overlap in time. -/
  ordered : runs.IsChain (fun r₁ r₂ ↦ r₁.stop ≤ r₂.start)
  /-- Every job has a unique completing run in `runs`. -/
  complete_unique :
    ∀ j : Fin I.n, ∃! k : Fin runs.length, (runs[k]).job = j ∧ (runs[k]).completed = true

namespace Schedule

/-- Ordering of arbitrary indices along `S.runs`: if `a < b`, then run `a` ends at or before
run `b` starts. -/
theorem stop_le_start_of_lt {I : Instance} (S : Schedule I) {a b : Fin S.runs.length}
    (hab : a < b) : (S.runs[a]).stop ≤ (S.runs[b]).start := by
  have hrel : ∀ i j : ℕ, (hi : i < S.runs.length) → (hj : j < S.runs.length) → i < j →
      (S.runs[i]'hi).stop ≤ (S.runs[j]'hj).start := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ m ih =>
      have hstep : (S.runs[m]'(by omega)).stop ≤ (S.runs[m + 1]'hj).start :=
        List.isChain_iff_getElem.mp S.ordered m (by omega)
      by_cases him : i = m
      · subst him; exact hstep
      · have hprev := ih (by omega) (by omega)
        exact le_trans hprev (le_trans (S.runs[m]'(by omega)).start_le_stop hstep)
  exact hrel a.val b.val a.isLt b.isLt hab

/-- The index in `S.runs` of the unique completing run of job `j`. -/
noncomputable def completionIdx {I : Instance} (S : Schedule I) (j : Fin I.n) :
    Fin S.runs.length :=
  (S.complete_unique j).choose

/-- The run at `S.completionIdx j` belongs to job `j` and is a completing run. -/
theorem completionIdx_spec {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (S.runs[S.completionIdx j]).job = j ∧ (S.runs[S.completionIdx j]).completed = true :=
  (S.complete_unique j).choose_spec.1

/-- Uniqueness of `S.completionIdx j`. -/
theorem completionIdx_eq_of {I : Instance} (S : Schedule I) {j : Fin I.n}
    {k : Fin S.runs.length} (hj : (S.runs[k]).job = j) (hc : (S.runs[k]).completed = true) :
    k = S.completionIdx j :=
  (S.complete_unique j).choose_spec.2 k ⟨hj, hc⟩

/-- Distinct jobs have distinct completing run indices. -/
theorem completionIdx_injective {I : Instance} (S : Schedule I) :
    Function.Injective S.completionIdx := by
  intro i j hij
  have hi := (S.completionIdx_spec i).1
  have hj := (S.completionIdx_spec j).1
  have hrun : S.runs[S.completionIdx i] = S.runs[S.completionIdx j] := by
    simp only [hij]
  rw [hrun] at hi
  exact hi.symm.trans hj

/-- The completing run of job `j` in schedule `S`. -/
noncomputable def completionRun {I : Instance} (S : Schedule I) (j : Fin I.n) : Run I :=
  S.runs[S.completionIdx j]

/-- `S.completionRun j` belongs to `S.runs`. -/
theorem completionRun_mem {I : Instance} (S : Schedule I) (j : Fin I.n) :
    S.completionRun j ∈ S.runs :=
  List.getElem_mem _

/-- The job of `S.completionRun j` is `j`. -/
theorem completionRun_job {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (S.completionRun j).job = j :=
  (S.completionIdx_spec j).1

/-- `S.completionRun j` has `completed = true`. -/
theorem completionRun_completed {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (S.completionRun j).completed = true :=
  (S.completionIdx_spec j).2

/-- The final (completing) start time `s_j` of job `j` in schedule `S`. -/
noncomputable def finalStart {I : Instance} (S : Schedule I) (j : Fin I.n) : ℝ :=
  (S.completionRun j).start

/-- The completion time `C_j = s_j + p_j` of job `j` in schedule `S`. -/
noncomputable def completionTime {I : Instance} (S : Schedule I) (j : Fin I.n) : ℝ :=
  (S.completionRun j).stop

/-- `finalStart` equals the start time of the completing run at index `S.completionIdx j`. -/
theorem finalStart_eq_getElem {I : Instance} (S : Schedule I) (j : Fin I.n) :
    S.finalStart j = (S.runs[S.completionIdx j]).start := by rfl

/-- `completionTime` equals the stop time of the completing run at index `S.completionIdx j`. -/
theorem completionTime_eq_getElem {I : Instance} (S : Schedule I) (j : Fin I.n) :
    S.completionTime j = (S.runs[S.completionIdx j]).stop := by rfl

/-- The start time of `S.completionRun j` is `S.finalStart j`. -/
@[simp]
theorem completionRun_start {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (S.completionRun j).start = S.finalStart j := by rfl

/-- The stop time of `S.completionRun j` is `S.completionTime j`. -/
@[simp]
theorem completionRun_stop {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (S.completionRun j).stop = S.completionTime j := by rfl

/-- If run `k` completes job `j`, then its start is `S.finalStart j` and its stop is
`S.completionTime j`. -/
theorem start_stop_eq_of_completed {I : Instance} (S : Schedule I) {k : Fin S.runs.length}
    {j : Fin I.n} (hj : (S.runs[k]).job = j) (hc : (S.runs[k]).completed = true) :
    (S.runs[k]).start = S.finalStart j ∧ (S.runs[k]).stop = S.completionTime j := by
  have hk := S.completionIdx_eq_of hj hc
  constructor
  · change (S.runs[k]).start = (S.runs[S.completionIdx j]).start
    simp only [hk]
  · change (S.runs[k]).stop = (S.runs[S.completionIdx j]).stop
    simp only [hk]

/-- A job's final start time is at least its release time. -/
theorem release_le_finalStart {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (I.jobs j).release ≤ S.finalStart j := by
  have h := (S.completionRun j).release_le_start
  rw [completionRun, (S.completionIdx_spec j).1] at h
  exact h

/-- A job's final start time is nonnegative. -/
theorem finalStart_nonneg {I : Instance} (S : Schedule I) (j : Fin I.n) :
    0 ≤ S.finalStart j :=
  le_trans (I.jobs j).release_nonneg (S.release_le_finalStart j)

/-- Completion time equals final start time plus processing time. -/
theorem completionTime_eq {I : Instance} (S : Schedule I) (j : Fin I.n) :
    S.completionTime j = S.finalStart j + (I.jobs j).processing := by
  have h := (S.completionRun j).stop_eq_of_completed (S.completionIdx_spec j).2
  rw [completionRun, (S.completionIdx_spec j).1] at h
  exact h

/-- For unit-sized jobs, completion time equals final start time plus `1`. -/
theorem completionTime_eq_unit {I : Instance} (hI : I.IsUnit) (S : Schedule I) (j : Fin I.n) :
    S.completionTime j = S.finalStart j + 1 := by
  rw [S.completionTime_eq j, hI j]

/-- Completion time is nonnegative. -/
theorem completionTime_nonneg {I : Instance} (S : Schedule I) (j : Fin I.n) :
    0 ≤ S.completionTime j := by
  rw [S.completionTime_eq j]
  exact add_nonneg (S.finalStart_nonneg j) (I.jobs j).processing_nonneg

/-- For unit-sized jobs, completion time is at least `1`. -/
theorem one_le_completionTime_unit {I : Instance} (hI : I.IsUnit) (S : Schedule I) (j : Fin I.n) :
    1 ≤ S.completionTime j := by
  rw [S.completionTime_eq_unit hI j]
  linarith [S.finalStart_nonneg j]

/-- Distinct jobs have non-overlapping completing runs. -/
theorem pairwise_nonoverlap {I : Instance} (S : Schedule I) {i j : Fin I.n} (hij : i ≠ j) :
    S.completionTime i ≤ S.finalStart j ∨ S.completionTime j ≤ S.finalStart i := by
  have hne : S.completionIdx i ≠ S.completionIdx j := fun h ↦ hij (S.completionIdx_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (S.stop_le_start_of_lt hlt)
  · exact Or.inr (S.stop_le_start_of_lt hgt)

/-- The weighted makespan `W C_max = max_j (w_j C_j)` of schedule `S`. -/
noncomputable def weightedMakespan {I : Instance} (S : Schedule I) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr I.fin_nonempty)
    (fun j ↦ (I.jobs j).weight * S.completionTime j)

/-- Every job's weighted completion time is bounded by the weighted makespan. -/
theorem le_weightedMakespan {I : Instance} (S : Schedule I) (j : Fin I.n) :
    (I.jobs j).weight * S.completionTime j ≤ S.weightedMakespan :=
  Finset.le_sup' (fun i ↦ (I.jobs i).weight * S.completionTime i) (Finset.mem_univ j)

/-- Characterization of upper bounds on weighted makespan. -/
theorem weightedMakespan_le_iff {I : Instance} (S : Schedule I) {B : ℝ} :
    S.weightedMakespan ≤ B ↔ ∀ j : Fin I.n, (I.jobs j).weight * S.completionTime j ≤ B := by
  simp [weightedMakespan]

/-- Some job achieves the weighted makespan. -/
theorem exists_eq_weightedMakespan {I : Instance} (S : Schedule I) :
    ∃ j : Fin I.n, (I.jobs j).weight * S.completionTime j = S.weightedMakespan := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr I.fin_nonempty)
    (fun i ↦ (I.jobs i).weight * S.completionTime i)
  exact ⟨j, hj.symm⟩

/-- Weighted makespan is nonnegative. -/
theorem weightedMakespan_nonneg {I : Instance} (S : Schedule I) : 0 ≤ S.weightedMakespan := by
  let j₀ : Fin I.n := ⟨0, I.nonempty⟩
  exact le_trans (mul_nonneg (I.jobs j₀).weight_pos.le (S.completionTime_nonneg j₀))
    (S.le_weightedMakespan j₀)

/-- Weighted makespan is strictly positive on any unit-job instance. -/
theorem weightedMakespan_pos_unit {I : Instance} (hI : I.IsUnit) (S : Schedule I) :
    0 < S.weightedMakespan := by
  let j₀ : Fin I.n := ⟨0, I.nonempty⟩
  have h1 : 0 < (I.jobs j₀).weight * S.completionTime j₀ :=
    mul_pos (I.jobs j₀).weight_pos (lt_of_lt_of_le zero_lt_one (S.one_le_completionTime_unit hI j₀))
  exact lt_of_lt_of_le h1 (S.le_weightedMakespan j₀)

/-- Key packing bound for unit-sized jobs: if a nonempty subset `A` of unit jobs all start at or
after `t₀` in schedule `S`, then some job in `A` completes at or after `t₀ + |A|`. -/
theorem exists_completion_ge_card_add {I : Instance} (hI : I.IsUnit) (S : Schedule I)
    {A : Finset (Fin I.n)} (hA : A.Nonempty) {t₀ : ℝ}
    (hstart : ∀ j ∈ A, t₀ ≤ S.finalStart j) :
    ∃ j ∈ A, t₀ + (A.card : ℝ) ≤ S.completionTime j := by
  classical
  -- Induct on the cardinality of `A` using the minimum completion index in `A`.
  induction hcard : A.card generalizing A t₀ with
  | zero =>
    exact False.elim (hA.ne_empty (Finset.card_eq_zero.mp hcard))
  | succ m ih =>
    obtain ⟨j₀, hj₀A, hj₀min⟩ := A.exists_min_image S.completionIdx hA
    by_cases hm : m = 0
    · subst hm
      refine ⟨j₀, hj₀A, ?_⟩
      rw [S.completionTime_eq_unit hI j₀]
      have := hstart j₀ hj₀A
      push_cast
      linarith
    · have hA' : (A.erase j₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj₀A, hcard]
        omega
      have hcard' : (A.erase j₀).card = m := by
        rw [Finset.card_erase_of_mem hj₀A, hcard]
        omega
      have hstart' : ∀ j ∈ A.erase j₀, t₀ + 1 ≤ S.finalStart j := by
        intro j hj
        have hjA : j ∈ A := Finset.mem_of_mem_erase hj
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        have hle : S.completionIdx j₀ ≤ S.completionIdx j := hj₀min j hjA
        have hlt : S.completionIdx j₀ < S.completionIdx j :=
          lt_of_le_of_ne hle (fun heq ↦ hne (S.completionIdx_injective heq).symm)
        have hstep : S.completionTime j₀ ≤ S.finalStart j := S.stop_le_start_of_lt hlt
        rw [S.completionTime_eq_unit hI j₀] at hstep
        linarith [hstart j₀ hj₀A]
      obtain ⟨j, hjA', hjcomp⟩ := ih hA' hstart' hcard'
      refine ⟨j, Finset.mem_of_mem_erase hjA', ?_⟩
      push_cast
      linarith

/-- Consequence of the packing bound for weighted makespan: if a nonempty set `A` of unit jobs all
have weight `≥ w₀` and final start `≥ t₀`, then `w₀ * (t₀ + |A|) ≤ S.weightedMakespan`. -/
theorem mul_add_card_le_weightedMakespan {I : Instance} (hI : I.IsUnit) (S : Schedule I)
    {A : Finset (Fin I.n)} (hA : A.Nonempty) {w₀ t₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ j ∈ A, w₀ ≤ (I.jobs j).weight) (hstart : ∀ j ∈ A, t₀ ≤ S.finalStart j) :
    w₀ * (t₀ + (A.card : ℝ)) ≤ S.weightedMakespan := by
  obtain ⟨j, hjA, hjc⟩ := S.exists_completion_ge_card_add hI hA hstart
  have h1 : w₀ * (t₀ + (A.card : ℝ)) ≤ w₀ * S.completionTime j :=
    mul_le_mul_of_nonneg_left hjc hw₀
  have h2 : w₀ * S.completionTime j ≤ (I.jobs j).weight * S.completionTime j :=
    mul_le_mul_of_nonneg_right (hw j hjA) (S.completionTime_nonneg j)
  exact le_trans (le_trans h1 h2) (S.le_weightedMakespan j)

/-- Packing bound using release times directly: if every job in a nonempty set `A` of unit jobs has
weight `≥ w₀` and release time `≥ t₀`, then `w₀ * (t₀ + |A|) ≤ S.weightedMakespan`. -/
theorem mul_add_card_le_weightedMakespan_of_release {I : Instance} (hI : I.IsUnit) (S : Schedule I)
    {A : Finset (Fin I.n)} (hA : A.Nonempty) {w₀ t₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ j ∈ A, w₀ ≤ (I.jobs j).weight) (hrel : ∀ j ∈ A, t₀ ≤ (I.jobs j).release) :
    w₀ * (t₀ + (A.card : ℝ)) ≤ S.weightedMakespan :=
  S.mul_add_card_le_weightedMakespan hI hA hw₀ hw
    (fun j hj ↦ le_trans (hrel j hj) (S.release_le_finalStart j))

/-- Scaling all weights of an instance by `α > 0` leaves a schedule valid and scales its weighted
makespan by `α`. -/
def scaleWeights {I : Instance} (S : Schedule I) (α : ℝ) (hα : 0 < α) :
    Schedule (I.scaleWeights α hα) where
  runs := S.runs.map fun r ↦
    { job := r.job
      start := r.start
      stop := r.stop
      completed := r.completed
      release_le_start := r.release_le_start
      start_le_stop := r.start_le_stop
      stop_le_start_add := r.stop_le_start_add
      stop_eq_of_completed := r.stop_eq_of_completed
      stop_lt_of_interrupted := r.stop_lt_of_interrupted }
  ordered := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact List.isChain_iff_getElem.mp S.ordered i hi
  complete_unique j := by
    obtain ⟨k, hk, huniq⟩ := S.complete_unique j
    refine ⟨⟨k.val, by simp⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map]
      exact hk
    · intro k' hk'
      simp only [Fin.getElem_fin, List.getElem_map] at hk'
      have h' : (⟨k'.val, by simpa using k'.isLt⟩ : Fin S.runs.length) = k :=
        huniq ⟨k'.val, by simpa using k'.isLt⟩ hk'
      exact Fin.ext (by simpa using congrArg Fin.val h')

/-- Scaling weights scales the weighted makespan of a schedule by `α`. -/
theorem weightedMakespan_scaleWeights {I : Instance} (S : Schedule I) (α : ℝ) (hα : 0 < α) :
    (S.scaleWeights α hα).weightedMakespan = α * S.weightedMakespan := by
  have hcomp : ∀ j : Fin I.n, (S.scaleWeights α hα).completionTime j = S.completionTime j := by
    intro j
    let k' := (S.scaleWeights α hα).completionIdx j
    have hk'lt : k'.val < S.runs.length := by simpa [scaleWeights] using k'.isLt
    have hspec := (S.scaleWeights α hα).completionIdx_spec j
    have h1 : (S.runs[k'.val]'hk'lt).job = j ∧ (S.runs[k'.val]'hk'lt).completed = true := by
      simp only [scaleWeights, Fin.getElem_fin, List.getElem_map] at hspec
      exact hspec
    have hfin : (⟨k'.val, hk'lt⟩ : Fin S.runs.length) = S.completionIdx j :=
      S.completionIdx_eq_of (k := ⟨k'.val, hk'lt⟩) h1.1 h1.2
    have hstop : ((S.scaleWeights α hα).runs[k'.val]'k'.isLt).stop =
        (S.runs[k'.val]'hk'lt).stop := by
      simp [scaleWeights]
    change ((S.scaleWeights α hα).runs[k'.val]'k'.isLt).stop =
      (S.runs[(S.completionIdx j).val]).stop
    have hval : k'.val = (S.completionIdx j).val := congrArg Fin.val hfin
    rw [hstop]
    simp only [hval]
  apply le_antisymm
  · rw [weightedMakespan_le_iff]
    intro j
    rw [hcomp j]
    change α * (I.jobs j).weight * S.completionTime j ≤ α * S.weightedMakespan
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.le_weightedMakespan j) hα.le
  · obtain ⟨j, hj⟩ := S.exists_eq_weightedMakespan
    rw [← hj, ← mul_assoc]
    have hle := (S.scaleWeights α hα).le_weightedMakespan j
    rw [hcomp j] at hle
    exact hle

end Schedule

/-! ### Offline Optimal Weighted Makespan -/

section OfflineOpt

/-- Earliest-start times along a permutation `π` of the jobs of `I`: job `π i` starts as early as
possible subject to its release time and the completion of `π (i - 1)`. -/
def permStart (I : Instance) (π : Equiv.Perm (Fin I.n)) : ℕ → ℝ
  | 0 => if h : 0 < I.n then (I.jobs (π ⟨0, h⟩)).release else 0
  | k + 1 =>
    if h : k + 1 < I.n then
      max (I.jobs (π ⟨k + 1, h⟩)).release
        (permStart I π k + (I.jobs (π ⟨k, Nat.lt_of_succ_lt h⟩)).processing)
    else 0

/-- Base equation for `permStart` at index `0`. -/
@[simp]
theorem permStart_zero (I : Instance) (π : Equiv.Perm (Fin I.n)) :
    permStart I π 0 = (I.jobs (π ⟨0, I.nonempty⟩)).release := by
  simp [permStart, I.nonempty]

/-- Step equation for `permStart` at index `k + 1 < I.n`. -/
theorem permStart_succ (I : Instance) (π : Equiv.Perm (Fin I.n)) {k : ℕ} (hk : k + 1 < I.n) :
    permStart I π (k + 1) =
      max (I.jobs (π ⟨k + 1, hk⟩)).release
        (permStart I π k + (I.jobs (π ⟨k, Nat.lt_of_succ_lt hk⟩)).processing) := by
  simp [permStart, hk]

/-- The release time of `π ⟨k, hk⟩` is at most `permStart I π k`. -/
theorem release_le_permStart (I : Instance) (π : Equiv.Perm (Fin I.n)) {k : ℕ} (hk : k < I.n) :
    (I.jobs (π ⟨k, hk⟩)).release ≤ permStart I π k := by
  cases k with
  | zero => simp [permStart, hk]
  | succ m =>
    simp only [permStart, hk, ↓reduceDIte]
    exact le_max_left _ _

/-- Consecutive jobs along `π` do not overlap under `permStart`. -/
theorem permStart_add_processing_le (I : Instance) (π : Equiv.Perm (Fin I.n)) {k : ℕ}
    (hk : k + 1 < I.n) :
    permStart I π k + (I.jobs (π ⟨k, Nat.lt_of_succ_lt hk⟩)).processing ≤
      permStart I π (k + 1) := by
  simp only [permStart, hk, ↓reduceDIte]
  exact le_max_right _ _

/-- The non-preemptive earliest-start schedule corresponding to permutation `π`. -/
def permSchedule (I : Instance) (π : Equiv.Perm (Fin I.n)) : Schedule I where
  runs := List.ofFn fun idx : Fin I.n ↦
    { job := π idx
      start := permStart I π idx.val
      stop := permStart I π idx.val + (I.jobs (π idx)).processing
      completed := true
      release_le_start := release_le_permStart I π idx.isLt
      start_le_stop := le_add_of_nonneg_right (I.jobs (π idx)).processing_nonneg
      stop_le_start_add := le_rfl
      stop_eq_of_completed := fun _ ↦ rfl
      stop_lt_of_interrupted := fun h ↦ Bool.noConfusion h }
  ordered := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact permStart_add_processing_le I π (by omega)
  complete_unique j := by
    refine ⟨⟨(π.symm j).val, by simp⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_ofFn]
      exact ⟨by simp, trivial⟩
    · intro k ⟨hk, _⟩
      simp only [Fin.getElem_fin, List.getElem_ofFn] at hk
      have hfin : (⟨k.val, by simpa using k.isLt⟩ : Fin I.n) = π.symm j := by
        apply π.injective
        simpa using hk
      exact Fin.ext (by simpa using congrArg Fin.val hfin)

/-- Completion time of job `π idx` in `permSchedule I π`. -/
theorem permSchedule_completionTime (I : Instance) (π : Equiv.Perm (Fin I.n)) (idx : Fin I.n) :
    (permSchedule I π).completionTime (π idx) =
      permStart I π idx.val + (I.jobs (π idx)).processing := by
  have hk : (⟨idx.val, by simp [permSchedule]⟩ : Fin (permSchedule I π).runs.length) =
      (permSchedule I π).completionIdx (π idx) :=
    (permSchedule I π).completionIdx_eq_of (by simp [permSchedule]) (by simp [permSchedule])
  have hstop : ∀ k : Fin (permSchedule I π).runs.length,
      k = ⟨idx.val, by simp [permSchedule]⟩ →
      ((permSchedule I π).runs[k]).stop =
        permStart I π idx.val + (I.jobs (π idx)).processing := by
    rintro k rfl
    simp [permSchedule]
  exact hstop ((permSchedule I π).completionIdx (π idx)) hk.symm

/-- The offline optimal weighted makespan `opt(I)` of instance `I`, defined as the minimum
weighted makespan over all job orderings. -/
noncomputable def opt (I : Instance) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun π : Equiv.Perm (Fin I.n) ↦
    (permSchedule I π).weightedMakespan)

/-- Any permutation schedule gives an upper bound on `opt I`. -/
theorem opt_le_permSchedule (I : Instance) (π : Equiv.Perm (Fin I.n)) :
    opt I ≤ (permSchedule I π).weightedMakespan :=
  Finset.inf'_le (fun σ ↦ (permSchedule I σ).weightedMakespan) (Finset.mem_univ π)

/-- There exists an optimal schedule attaining `opt I`. -/
theorem exists_opt_schedule (I : Instance) :
    ∃ S : Schedule I, S.weightedMakespan = opt I := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin I.n) ↦ (permSchedule I σ).weightedMakespan)
  exact ⟨permSchedule I π, hπ.symm⟩

/-- Every valid schedule with restarts has weighted makespan at least `opt I`: restarts cannot
improve the offline optimum. -/
theorem opt_le_weightedMakespan {I : Instance} (S : Schedule I) :
    opt I ≤ S.weightedMakespan := by
  -- Sort jobs by their completing-run index in `S`.
  let key : Fin I.n → Fin S.runs.length := S.completionIdx
  let π : Equiv.Perm (Fin I.n) := Tuple.sort key
  have hmono : StrictMono (key ∘ π) := by
    have hmon : Monotone (key ∘ π) := Tuple.monotone_sort key
    intro a b hab
    exact lt_of_le_of_ne (hmon hab.le) fun heq ↦
      hab.ne (π.injective (S.completionIdx_injective heq))
  have hstart_le : ∀ k : ℕ, (hk : k < I.n) →
      permStart I π k ≤ S.finalStart (π ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      simp only [permStart, hk, ↓reduceDIte]
      exact S.release_le_finalStart _
    | succ m ih =>
      simp only [permStart, hk, ↓reduceDIte]
      apply max_le
      · exact S.release_le_finalStart _
      · have hprev := ih (Nat.lt_of_succ_lt hk)
        have hlt : S.completionIdx (π ⟨m, Nat.lt_of_succ_lt hk⟩) <
            S.completionIdx (π ⟨m + 1, hk⟩) := hmono (show (⟨m, _⟩ : Fin I.n) < ⟨m + 1, hk⟩ from
              Nat.lt_succ_self m)
        have hstep := S.stop_le_start_of_lt hlt
        change S.completionTime (π ⟨m, Nat.lt_of_succ_lt hk⟩) ≤ S.finalStart (π ⟨m + 1, hk⟩)
          at hstep
        rw [S.completionTime_eq] at hstep
        linarith
  refine le_trans (opt_le_permSchedule I π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  intro j
  let idx := π.symm j
  have hj : π idx = j := π.apply_symm_apply j
  rw [← hj, permSchedule_completionTime]
  have hcomp : permStart I π idx.val + (I.jobs (π idx)).processing ≤ S.completionTime (π idx) := by
    rw [S.completionTime_eq]
    linarith [hstart_le idx.val idx.isLt]
  exact le_trans (mul_le_mul_of_nonneg_left hcomp (I.jobs (π idx)).weight_pos.le)
    (S.le_weightedMakespan (π idx))

/-- `opt I` is nonnegative. -/
theorem opt_nonneg (I : Instance) : 0 ≤ opt I := by
  obtain ⟨S, hS⟩ := exists_opt_schedule I
  rw [← hS]
  exact S.weightedMakespan_nonneg

/-- `opt I` is strictly positive on any unit-job instance. -/
theorem opt_pos_unit {I : Instance} (hI : I.IsUnit) : 0 < opt I := by
  obtain ⟨S, hS⟩ := exists_opt_schedule I
  rw [← hS]
  exact S.weightedMakespan_pos_unit hI

/-- `opt I` equals the infimum of weighted makespans over all valid schedules with restarts. -/
theorem opt_eq_sInf (I : Instance) :
    opt I = sInf (Set.range fun S : Schedule I ↦ S.weightedMakespan) := by
  obtain ⟨S₀, hS₀⟩ := exists_opt_schedule I
  apply le_antisymm
  · refine le_csInf ⟨S₀.weightedMakespan, S₀, rfl⟩ ?_
    rintro _ ⟨S, rfl⟩
    exact opt_le_weightedMakespan S
  · exact csInf_le ⟨opt I, by rintro _ ⟨S, rfl⟩; exact opt_le_weightedMakespan S⟩ ⟨S₀, hS₀⟩

/-- Packing lower bound on `opt I` for unit-sized jobs: if every job in a nonempty set `A` has
weight `≥ w₀` and release time `≥ t₀`, then `w₀ * (t₀ + |A|) ≤ opt I`. -/
theorem mul_add_card_le_opt {I : Instance} (hI : I.IsUnit) {A : Finset (Fin I.n)}
    (hA : A.Nonempty) {w₀ t₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ j ∈ A, w₀ ≤ (I.jobs j).weight) (hrel : ∀ j ∈ A, t₀ ≤ (I.jobs j).release) :
    w₀ * (t₀ + (A.card : ℝ)) ≤ opt I := by
  obtain ⟨S, hS⟩ := exists_opt_schedule I
  rw [← hS]
  exact S.mul_add_card_le_weightedMakespan_of_release hI hA hw₀ hw hrel

/-- Scaling weights by `α > 0` scales `opt I` by `α`. -/
theorem opt_scaleWeights (I : Instance) (α : ℝ) (hα : 0 < α) :
    opt (I.scaleWeights α hα) = α * opt I := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_opt_schedule I
    calc
      opt (I.scaleWeights α hα) ≤ (S.scaleWeights α hα).weightedMakespan :=
        opt_le_weightedMakespan _
      _ = α * S.weightedMakespan := S.weightedMakespan_scaleWeights α hα
      _ = α * opt I := by rw [hS]
  · obtain ⟨S', hS'⟩ := exists_opt_schedule (I.scaleWeights α hα)
    have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
    let S : Schedule I :=
      { runs := S'.runs.map fun r ↦
          { job := r.job
            start := r.start
            stop := r.stop
            completed := r.completed
            release_le_start := r.release_le_start
            start_le_stop := r.start_le_stop
            stop_le_start_add := r.stop_le_start_add
            stop_eq_of_completed := r.stop_eq_of_completed
            stop_lt_of_interrupted := r.stop_lt_of_interrupted }
        ordered := by
          rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact List.isChain_iff_getElem.mp S'.ordered i hi
        complete_unique j := by
          obtain ⟨k, hk, huniq⟩ := S'.complete_unique j
          refine ⟨⟨k.val, by simp⟩, ?_, ?_⟩
          · simp only [Fin.getElem_fin, List.getElem_map]
            exact hk
          · intro k' hk'
            simp only [Fin.getElem_fin, List.getElem_map] at hk'
            have h' : (⟨k'.val, by simpa using k'.isLt⟩ : Fin S'.runs.length) = k :=
              huniq ⟨k'.val, by simpa using k'.isLt⟩ hk'
            exact Fin.ext (by simpa using congrArg Fin.val h') }
    have hms : α * S.weightedMakespan ≤ S'.weightedMakespan := by
      obtain ⟨j, hj⟩ := S.exists_eq_weightedMakespan
      rw [← hj, ← mul_assoc]
      have hcomp : S.completionTime j = S'.completionTime j := by
        let k := S.completionIdx j
        have hklt : k.val < S'.runs.length := by simpa [S] using k.isLt
        have hspec := S.completionIdx_spec j
        have h1 : (S'.runs[k.val]'hklt).job = j ∧ (S'.runs[k.val]'hklt).completed = true := by
          simp only [S, Fin.getElem_fin, List.getElem_map] at hspec
          exact hspec
        have hfin : (⟨k.val, hklt⟩ : Fin S'.runs.length) = S'.completionIdx j :=
          S'.completionIdx_eq_of (k := ⟨k.val, hklt⟩) h1.1 h1.2
        have hstop : (S.runs[k.val]'k.isLt).stop = (S'.runs[k.val]'hklt).stop := by
          simp [S]
        change (S.runs[k.val]'k.isLt).stop = (S'.runs[(S'.completionIdx j).val]).stop
        have hval : k.val = (S'.completionIdx j).val := congrArg Fin.val hfin
        rw [hstop]
        simp only [hval]
      rw [hcomp]
      exact S'.le_weightedMakespan j
    calc
      α * opt I ≤ α * S.weightedMakespan :=
        mul_le_mul_of_nonneg_left (opt_le_weightedMakespan S) hα.le
      _ ≤ S'.weightedMakespan := hms
      _ = opt (I.scaleWeights α hα) := hS'

/-- Deleting a job from an instance cannot increase the offline optimum. -/
theorem opt_deleteJob_le (I : Instance) (hn : 1 < I.n) (q : Fin I.n) :
    opt (I.deleteJob hn q) ≤ opt I := by
  obtain ⟨S, hS⟩ := exists_opt_schedule I
  let emb : Fin (I.deleteJob hn q).n ↪ Fin I.n := I.deleteEmbed hn q
  let key : Fin (I.deleteJob hn q).n → Fin S.runs.length := fun j ↦ S.completionIdx (emb j)
  let π : Equiv.Perm (Fin (I.deleteJob hn q).n) := Tuple.sort key
  have hkey_inj : Function.Injective key := S.completionIdx_injective.comp emb.injective
  have hmono : StrictMono (key ∘ π) := by
    have hmon : Monotone (key ∘ π) := Tuple.monotone_sort key
    intro a b hab
    exact lt_of_le_of_ne (hmon hab.le) fun heq ↦
      hab.ne (π.injective (hkey_inj heq))
  have hstart_le : ∀ k : ℕ, (hk : k < (I.deleteJob hn q).n) →
      permStart (I.deleteJob hn q) π k ≤ S.finalStart (emb (π ⟨k, hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [permStart, hk, ↓reduceDIte]
      exact S.release_le_finalStart _
    | succ m ih =>
      simp only [permStart, hk, ↓reduceDIte]
      apply max_le
      · exact S.release_le_finalStart _
      · have hprev := ih (Nat.lt_of_succ_lt hk)
        have hlt : S.completionIdx (emb (π ⟨m, Nat.lt_of_succ_lt hk⟩)) <
            S.completionIdx (emb (π ⟨m + 1, hk⟩)) :=
          hmono (show (⟨m, _⟩ : Fin (I.deleteJob hn q).n) < ⟨m + 1, hk⟩ from Nat.lt_succ_self m)
        have hstep := S.stop_le_start_of_lt hlt
        change S.completionTime (emb (π ⟨m, Nat.lt_of_succ_lt hk⟩)) ≤
          S.finalStart (emb (π ⟨m + 1, hk⟩)) at hstep
        rw [S.completionTime_eq] at hstep
        have hp : ((I.deleteJob hn q).jobs (π ⟨m, Nat.lt_of_succ_lt hk⟩)).processing =
            (I.jobs (emb (π ⟨m, Nat.lt_of_succ_lt hk⟩))).processing := rfl
        rw [hp]
        linarith
  rw [← hS]
  refine le_trans (opt_le_permSchedule (I.deleteJob hn q) π) ?_
  rw [Schedule.weightedMakespan_le_iff]
  intro j
  let idx := π.symm j
  have hj : π idx = j := π.apply_symm_apply j
  rw [← hj, permSchedule_completionTime]
  have hcomp : permStart (I.deleteJob hn q) π idx.val +
      ((I.deleteJob hn q).jobs (π idx)).processing ≤ S.completionTime (emb (π idx)) := by
    rw [S.completionTime_eq]
    have hp : ((I.deleteJob hn q).jobs (π idx)).processing = (I.jobs (emb (π idx))).processing :=
      rfl
    rw [hp]
    linarith [hstart_le idx.val idx.isLt]
  have hw : ((I.deleteJob hn q).jobs (π idx)).weight = (I.jobs (emb (π idx))).weight := rfl
  rw [hw]
  exact le_trans (mul_le_mul_of_nonneg_left hcomp (I.jobs (emb (π idx))).weight_pos.le)
    (S.le_weightedMakespan (emb (π idx)))

end OfflineOpt

/-! ### Online Causality, Online Algorithms, and Competitive Ratio -/

section OnlineAlgorithms

/-- Two instances `I₁` and `I₂` agree strictly before time `T` when `I₂` extends `I₁` solely by
additional jobs whose release times are at least `T`. -/
def AgreesBefore (I₁ I₂ : Instance) (h : I₁.n ≤ I₂.n) (T : ℝ) : Prop :=
  (∀ j : Fin I₁.n, I₂.jobs (Fin.castLE h j) = I₁.jobs j) ∧
  (∀ j : Fin I₂.n, I₁.n ≤ j.val → T ≤ (I₂.jobs j).release)

/-- Constructor characterization of `AgreesBefore`. -/
theorem agreesBefore_iff (I₁ I₂ : Instance) (h : I₁.n ≤ I₂.n) (T : ℝ) :
    AgreesBefore I₁ I₂ h T ↔
      (∀ j : Fin I₁.n, I₂.jobs (Fin.castLE h j) = I₁.jobs j) ∧
      (∀ j : Fin I₂.n, I₁.n ≤ j.val → T ≤ (I₂.jobs j).release) :=
  Iff.rfl

/-- Existing jobs agree in `I₁` and `I₂`. -/
theorem AgreesBefore.jobs_eq {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    (hag : AgreesBefore I₁ I₂ h T) (j : Fin I₁.n) :
    I₂.jobs (Fin.castLE h j) = I₁.jobs j :=
  hag.1 j

/-- New jobs in `I₂` arrive at or after `T`. -/
theorem AgreesBefore.release_ge {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    (hag : AgreesBefore I₁ I₂ h T) {j : Fin I₂.n} (hj : I₁.n ≤ j.val) :
    T ≤ (I₂.jobs j).release :=
  hag.2 j hj

/-- A run truncated to the strict-past horizon `[0, T)`: used to state online causality cleanly. -/
@[ext]
structure TruncatedRun (n : ℕ) where
  /-- Job index. -/
  job : Fin n
  /-- Run start time (strictly before `T`). -/
  start : ℝ
  /-- Truncated stop time (`min r.stop T`). -/
  stop : ℝ
  /-- True iff the run completed strictly before `T`. -/
  completed : Bool

/-- Truncate a run of `I` to `[0, T)`, returning `none` if the run starts at or after `T`. -/
noncomputable def truncateRun {I : Instance} (T : ℝ) (r : Run I) : Option (TruncatedRun I.n) := by
  classical
  exact if r.stop < T then
    some ⟨r.job, r.start, r.stop, r.completed⟩
  else if r.start < T then
    some ⟨r.job, r.start, T, false⟩
  else
    none

/-- `truncateRun` on a run ending strictly before `T`. -/
theorem truncateRun_of_stop_lt {I : Instance} {T : ℝ} {r : Run I} (h : r.stop < T) :
    truncateRun T r = some ⟨r.job, r.start, r.stop, r.completed⟩ := by
  classical
  simp [truncateRun, h]

/-- `truncateRun` on a run straddling `T` (`r.start < T ≤ r.stop`). -/
theorem truncateRun_of_start_lt_of_le_stop {I : Instance} {T : ℝ} {r : Run I}
    (h1 : r.start < T) (h2 : T ≤ r.stop) :
    truncateRun T r = some ⟨r.job, r.start, T, false⟩ := by
  classical
  simp [truncateRun, not_lt.mpr h2, h1]

/-- `truncateRun` on a run starting at or after `T`. -/
theorem truncateRun_of_le_start {I : Instance} {T : ℝ} {r : Run I} (h : T ≤ r.start) :
    truncateRun T r = none := by
  classical
  have h2 : T ≤ r.stop := le_trans h r.start_le_stop
  simp [truncateRun, not_lt.mpr h, not_lt.mpr h2]

/-- Lift a truncated run along `Fin.castLE h`. -/
def TruncatedRun.castLE {m n : ℕ} (h : m ≤ n) (tr : TruncatedRun m) : TruncatedRun n where
  job := Fin.castLE h tr.job
  start := tr.start
  stop := tr.stop
  completed := tr.completed

/-- Evaluation of `TruncatedRun.castLE` on a constructor. -/
@[simp]
theorem TruncatedRun.castLE_mk {m n : ℕ} (h : m ≤ n) (j : Fin m) (s e : ℝ) (c : Bool) :
    TruncatedRun.castLE h ⟨j, s, e, c⟩ = ⟨Fin.castLE h j, s, e, c⟩ := by rfl

/-- Truncated execution trace of schedule `S` on `[0, T)`. -/
noncomputable def Schedule.traceBefore {I : Instance} (S : Schedule I) (T : ℝ) :
    List (TruncatedRun I.n) :=
  S.runs.filterMap (truncateRun T)

/-- Two schedules `S₁` (on `I₁`) and `S₂` (on `I₂`) agree strictly before time `T` when their
truncated traces on `[0, T)` coincide under `Fin.castLE h`. -/
def ScheduleAgreesBefore {I₁ I₂ : Instance} (h : I₁.n ≤ I₂.n) (T : ℝ)
    (S₁ : Schedule I₁) (S₂ : Schedule I₂) : Prop :=
  (S₁.traceBefore T).map (TruncatedRun.castLE h) = S₂.traceBefore T

/-- Constructing `ScheduleAgreesBefore` directly from `filterMap` equality on `runs`. -/
theorem scheduleAgreesBefore_of_runs {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂}
    (heq : (S₁.runs.filterMap (truncateRun T)).map (TruncatedRun.castLE h) =
      S₂.runs.filterMap (truncateRun T)) :
    ScheduleAgreesBefore h T S₁ S₂ :=
  heq

/-- If `S₁` and `S₂` agree before `T` and run `r₁ ∈ S₁.runs` ends strictly before `T`, then the
exact same run appears in `S₂.runs`. -/
theorem ScheduleAgreesBefore.mem_of_stop_lt {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂} (hag : ScheduleAgreesBefore h T S₁ S₂)
    {r₁ : Run I₁} (hr₁ : r₁ ∈ S₁.runs) (hlt : r₁.stop < T) :
    ∃ r₂ ∈ S₂.runs, r₂.job = Fin.castLE h r₁.job ∧ r₂.start = r₁.start ∧
      r₂.stop = r₁.stop ∧ r₂.completed = r₁.completed := by
  classical
  have htr₁ : (⟨r₁.job, r₁.start, r₁.stop, r₁.completed⟩ : TruncatedRun I₁.n) ∈
      S₁.traceBefore T := by
    rw [Schedule.traceBefore, List.mem_filterMap]
    exact ⟨r₁, hr₁, by simp [truncateRun, hlt]⟩
  have htr₂ : (⟨Fin.castLE h r₁.job, r₁.start, r₁.stop, r₁.completed⟩ : TruncatedRun I₂.n) ∈
      S₂.traceBefore T := by
    rw [← hag, List.mem_map]
    exact ⟨_, htr₁, rfl⟩
  rw [Schedule.traceBefore, List.mem_filterMap] at htr₂
  obtain ⟨r₂, hr₂, hEq⟩ := htr₂
  simp only [truncateRun] at hEq
  split_ifs at hEq with h2lt h2start
  · simp only [Option.some.injEq, TruncatedRun.mk.injEq] at hEq
    exact ⟨r₂, hr₂, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2⟩
  · simp only [Option.some.injEq, TruncatedRun.mk.injEq] at hEq
    linarith [hEq.2.2.1]

/-- Converse direction: if `S₁` and `S₂` agree before `T` and run `r₂ ∈ S₂.runs` ends strictly
before `T`, then the exact same run appears in `S₁.runs`. -/
theorem ScheduleAgreesBefore.mem_of_stop_lt_symm {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂} (hag : ScheduleAgreesBefore h T S₁ S₂)
    {r₂ : Run I₂} (hr₂ : r₂ ∈ S₂.runs) (hlt : r₂.stop < T) :
    ∃ r₁ ∈ S₁.runs, Fin.castLE h r₁.job = r₂.job ∧ r₁.start = r₂.start ∧
      r₁.stop = r₂.stop ∧ r₁.completed = r₂.completed := by
  classical
  have htr₂ : (⟨r₂.job, r₂.start, r₂.stop, r₂.completed⟩ : TruncatedRun I₂.n) ∈
      S₂.traceBefore T := by
    rw [Schedule.traceBefore, List.mem_filterMap]
    exact ⟨r₂, hr₂, by simp [truncateRun, hlt]⟩
  rw [← hag, List.mem_map] at htr₂
  obtain ⟨tr₁, htr₁, hcast⟩ := htr₂
  rw [Schedule.traceBefore, List.mem_filterMap] at htr₁
  obtain ⟨r₁, hr₁, hEq⟩ := htr₁
  simp only [truncateRun] at hEq
  split_ifs at hEq with h1lt h1start
  · simp only [Option.some.injEq] at hEq
    subst hEq
    simp only [TruncatedRun.castLE, TruncatedRun.mk.injEq] at hcast
    exact ⟨r₁, hr₁, hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2⟩
  · simp only [Option.some.injEq] at hEq
    subst hEq
    simp only [TruncatedRun.castLE, TruncatedRun.mk.injEq] at hcast
    linarith [hcast.2.2.1]

/-- If `S₁` and `S₂` agree before `T` and job `j` completes strictly before `T` in `S₁`, then it
completes at the exact same time in `S₂`. -/
theorem ScheduleAgreesBefore.completionTime_eq_of_lt {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂} (hag : ScheduleAgreesBefore h T S₁ S₂)
    {j : Fin I₁.n} (hlt : S₁.completionTime j < T) :
    S₂.completionTime (Fin.castLE h j) = S₁.completionTime j := by
  have hmem : S₁.completionRun j ∈ S₁.runs := List.getElem_mem _
  obtain ⟨r₂, hr₂, hjob, _, hstop, hcomp⟩ := hag.mem_of_stop_lt hmem hlt
  obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hr₂
  have hj₁ : (S₁.completionRun j).job = j := (S₁.completionIdx_spec j).1
  have hc₁ : (S₁.completionRun j).completed = true := (S₁.completionIdx_spec j).2
  rw [hj₁] at hjob
  rw [hc₁] at hcomp
  have hidx : (⟨k, hk.1⟩ : Fin S₂.runs.length) = S₂.completionIdx (Fin.castLE h j) :=
    S₂.completionIdx_eq_of (by simpa [hk.2] using hjob) (by simpa [hk.2] using hcomp)
  have hval : (S₂.completionIdx (Fin.castLE h j)).val = k := (congrArg Fin.val hidx).symm
  change (S₂.runs[(S₂.completionIdx (Fin.castLE h j)).val]).stop = (S₁.completionRun j).stop
  simp only [hval, hk.2, hstop]

/-- If `S₁` and `S₂` agree before `T` and run `r₁ ∈ S₁.runs` is active across `T`
(`r₁.start < T ≤ r₁.stop`), then `S₂.runs` has a run of the same job starting at `r₁.start` and
ending at or after `T`. -/
theorem ScheduleAgreesBefore.active_across {I₁ I₂ : Instance} {h : I₁.n ≤ I₂.n} {T : ℝ}
    {S₁ : Schedule I₁} {S₂ : Schedule I₂} (hag : ScheduleAgreesBefore h T S₁ S₂)
    {r₁ : Run I₁} (hr₁ : r₁ ∈ S₁.runs) (hstart : r₁.start < T) (hstop : T ≤ r₁.stop) :
    ∃ r₂ ∈ S₂.runs, r₂.job = Fin.castLE h r₁.job ∧ r₂.start = r₁.start ∧ T ≤ r₂.stop := by
  classical
  have hnotlt : ¬ r₁.stop < T := not_lt.mpr hstop
  have htr₁ : (⟨r₁.job, r₁.start, T, false⟩ : TruncatedRun I₁.n) ∈ S₁.traceBefore T := by
    rw [Schedule.traceBefore, List.mem_filterMap]
    exact ⟨r₁, hr₁, by simp [truncateRun, hnotlt, hstart]⟩
  have htr₂ : (⟨Fin.castLE h r₁.job, r₁.start, T, false⟩ : TruncatedRun I₂.n) ∈
      S₂.traceBefore T := by
    rw [← hag, List.mem_map]
    exact ⟨_, htr₁, rfl⟩
  rw [Schedule.traceBefore, List.mem_filterMap] at htr₂
  obtain ⟨r₂, hr₂, hEq⟩ := htr₂
  simp only [truncateRun] at hEq
  split_ifs at hEq with h2lt h2start
  · simp only [Option.some.injEq, TruncatedRun.mk.injEq] at hEq
    linarith [hEq.2.2.1]
  · simp only [Option.some.injEq, TruncatedRun.mk.injEq] at hEq
    exact ⟨r₂, hr₂, hEq.1, hEq.2.1, not_lt.mp h2lt⟩

/-- A deterministic online algorithm for the general problem `1 | r_j, online, restart | W C_max`.
Causality requires that on any two instances agreeing strictly before time `T`, the algorithm's
schedules agree strictly before time `T`. -/
structure OnlineAlgorithm where
  /-- Schedule produced by the algorithm on instance `I`. -/
  run : (I : Instance) → Schedule I
  /-- Online causality on every strict-past prefix `[0, T)`. -/
  causal : ∀ {I₁ I₂ : Instance} (h : I₁.n ≤ I₂.n) (T : ℝ),
    AgreesBefore I₁ I₂ h T → ScheduleAgreesBefore h T (run I₁) (run I₂)

/-- A deterministic online algorithm for the unit-sized job problem
`1 | r_j, online, p_j = 1, restart | W C_max`. -/
structure OnlineUnitAlgorithm where
  /-- Schedule produced by the algorithm on a unit-job instance `I`. -/
  run : (I : Instance) → I.IsUnit → Schedule I
  /-- Online causality on every strict-past prefix `[0, T)` for unit-job instances. -/
  causal : ∀ {I₁ I₂ : Instance} (h₁ : I₁.IsUnit) (h₂ : I₂.IsUnit) (h : I₁.n ≤ I₂.n) (T : ℝ),
    AgreesBefore I₁ I₂ h T → ScheduleAgreesBefore h T (run I₁ h₁) (run I₂ h₂)

/-- An online algorithm `A` is `c`-competitive if `alg(I) ≤ c · opt(I)` for all instances `I`. -/
def IsCompetitive (A : OnlineAlgorithm) (c : ℝ) : Prop :=
  ∀ I : Instance, (A.run I).weightedMakespan ≤ c * opt I

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff (A : OnlineAlgorithm) (c : ℝ) :
    IsCompetitive A c ↔ ∀ I : Instance, (A.run I).weightedMakespan ≤ c * opt I :=
  Iff.rfl

/-- Applying `IsCompetitive A c` to an instance `I`. -/
theorem IsCompetitive.le {A : OnlineAlgorithm} {c : ℝ} (h : IsCompetitive A c) (I : Instance) :
    (A.run I).weightedMakespan ≤ c * opt I :=
  h I

/-- A unit-job online algorithm `A` is `c`-competitive if `alg(I) ≤ c · opt(I)` for all unit-job
instances `I`. -/
def IsUnitCompetitive (A : OnlineUnitAlgorithm) (c : ℝ) : Prop :=
  ∀ (I : Instance) (hI : I.IsUnit), (A.run I hI).weightedMakespan ≤ c * opt I

/-- Characterization of `IsUnitCompetitive`. -/
theorem isUnitCompetitive_iff (A : OnlineUnitAlgorithm) (c : ℝ) :
    IsUnitCompetitive A c ↔
      ∀ (I : Instance) (hI : I.IsUnit), (A.run I hI).weightedMakespan ≤ c * opt I :=
  Iff.rfl

/-- Applying `IsUnitCompetitive A c` to a unit-job instance `I`. -/
theorem IsUnitCompetitive.le {A : OnlineUnitAlgorithm} {c : ℝ} (h : IsUnitCompetitive A c)
    (I : Instance) (hI : I.IsUnit) :
    (A.run I hI).weightedMakespan ≤ c * opt I :=
  h I hI

/-- The competitive ratio of a general online algorithm `A`, valued in `ℝ≥0∞` to handle unbounded
algorithms without totalization artifacts. -/
noncomputable def competitiveRatio (A : OnlineAlgorithm) : ENNReal :=
  ⨆ (I : {I : Instance // 0 < opt I}),
    ENNReal.ofReal ((A.run I.1).weightedMakespan / opt I.1)

/-- The competitive ratio of a unit-job online algorithm `A`, valued in `ℝ≥0∞`. -/
noncomputable def unitCompetitiveRatio (A : OnlineUnitAlgorithm) : ENNReal :=
  ⨆ (I : {I : Instance // I.IsUnit}),
    ENNReal.ofReal ((A.run I.1 I.2).weightedMakespan / opt I.1)

/-- Lower bound on `competitiveRatio A` from a single witness instance with `0 < opt I`. -/
theorem ofReal_le_competitiveRatio {A : OnlineAlgorithm} {I : Instance} (hopt : 0 < opt I)
    {c : ℝ} (hc : c ≤ (A.run I).weightedMakespan / opt I) :
    ENNReal.ofReal c ≤ competitiveRatio A :=
  le_trans (ENNReal.ofReal_le_ofReal hc)
    (le_iSup (fun J : {J : Instance // 0 < opt J} ↦
      ENNReal.ofReal ((A.run J.1).weightedMakespan / opt J.1)) ⟨I, hopt⟩)

/-- Lower bound on `unitCompetitiveRatio A` from a single unit-job witness instance. -/
theorem ofReal_le_unitCompetitiveRatio {A : OnlineUnitAlgorithm} {I : Instance} (hI : I.IsUnit)
    {c : ℝ} (hc : c ≤ (A.run I hI).weightedMakespan / opt I) :
    ENNReal.ofReal c ≤ unitCompetitiveRatio A :=
  le_trans (ENNReal.ofReal_le_ofReal hc)
    (le_iSup (fun J : {J : Instance // J.IsUnit} ↦
      ENNReal.ofReal ((A.run J.1 J.2).weightedMakespan / opt J.1)) ⟨I, hI⟩)

/-- Upper bound on `unitCompetitiveRatio A` from `c`-competitiveness. -/
theorem unitCompetitiveRatio_le_ofReal {A : OnlineUnitAlgorithm} {c : ℝ}
    (hc : IsUnitCompetitive A c) :
    unitCompetitiveRatio A ≤ ENNReal.ofReal c := by
  refine iSup_le fun ⟨I, hI⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ (opt_pos_unit hI)).mpr (hc I hI)

end OnlineAlgorithms

end Papers.arxiv_2510_09589
