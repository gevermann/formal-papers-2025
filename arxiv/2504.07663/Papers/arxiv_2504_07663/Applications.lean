module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.LPRelaxation
public import PaperLib.Combinatorics.Optimization.BipartiteAssignment

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicative Assignment with Upgrades: Scheduling Reduction and Integrality Counterexamples

Formalizes the reduction of scheduling with upgrades on uniformly related machines (minimizing
average completion time) to multiplicative assignment with upgrades, together with the three
integrality-gap counterexamples for natural extensions (non-complete bipartite graphs, partition
matroid constraints on upgraded suppliers, and simultaneous supplier-customer upgrading) from
Section 5 of Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, and Ruilong Zhang,
*Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.SchedulingInstance`, `Papers.arxiv_2504_07663.IsValidSchedule`,
  `Papers.arxiv_2504_07663.SchedulingInstance.avgCompletionTime`,
  `Papers.arxiv_2504_07663.SchedulingInstance.avgCompletionTime_eq_sum_slotWeight`,
  `Papers.arxiv_2504_07663.SchedulingInstance.lowestSlots`,
  `Papers.arxiv_2504_07663.SchedulingInstance.lowestSlots_isPrefix`,
  `Papers.arxiv_2504_07663.SchedulingInstance.toAssignmentInstance`,
  `Papers.arxiv_2504_07663.SchedulingInstance.min_avgCompletionTime_eq_min_cost`,
  `Papers.arxiv_2504_07663.SchedulingInstance.scheduling_reduction_iff`: scheduling with upgrades
  on uniformly related machines and its exact reduction keeping the `|I|` lowest-weight slots.
* `Papers.arxiv_2504_07663.singleMachineTwoJobs_rectCost_ne_avgCompletionTime`: counterexample
  witnessing `1 / 2 ≠ 3 / 2` when keeping `m = 1` slot instead of `n = 2` slots.
* `Papers.arxiv_2504_07663.restrictedLPPolytope`, `Papers.arxiv_2504_07663.nonCompleteInst`,
  `Papers.arxiv_2504_07663.nonCompleteFracVec`,
  `Papers.arxiv_2504_07663.nonCompleteInst_integral_ge_five`,
  `Papers.arxiv_2504_07663.lpObj_nonCompleteFracVec`,
  `Papers.arxiv_2504_07663.nonComplete_no_integral_opt`: non-complete bipartite graph
  integrality counterexample (`9 / 2 < 5`).
* `Papers.arxiv_2504_07663.partitionMatroidInst`,
  `Papers.arxiv_2504_07663.partitionMatroidLPPolytope`,
  `Papers.arxiv_2504_07663.partitionMatroidFracVec`,
  `Papers.arxiv_2504_07663.partitionMatroidInst_cost_ge_twentyThree`,
  `Papers.arxiv_2504_07663.lpObj_partitionMatroidFracVec`,
  `Papers.arxiv_2504_07663.partitionMatroid_no_integral_opt`: supplier partition-matroid
  integrality counterexample (`114 / 5 < 23`).
* `Papers.arxiv_2504_07663.DualUpgradeInstance`, `Papers.arxiv_2504_07663.dualLPPolytope`,
  `Papers.arxiv_2504_07663.dualCounterexampleInst`, `Papers.arxiv_2504_07663.dualFracVec`,
  `Papers.arxiv_2504_07663.dualCounterexampleInst_integral_ge_113`,
  `Papers.arxiv_2504_07663.dualLPObj_dualFracVec`,
  `Papers.arxiv_2504_07663.dualUpgrading_no_integral_opt`: simultaneous supplier-and-customer
  upgrade integrality counterexample (`112 < 113`).

## Source correspondence

* `main.tex`, Section 5 (`\label{secApplications}`,
  lines 1137–1374):
  * Section 5.1 (`\label{secSchedulingUpgrades}`, lines 1148–1195,
    `\Cref{fig:scheduling-reduction}`): `SchedulingInstance`, `SchedulingInstance.slotWeight`,
    `IsValidSchedule`, `SchedulingInstance.jobCompletionTime`,
    `SchedulingInstance.avgCompletionTime`,
    `SchedulingInstance.avgCompletionTime_eq_sum_slotWeight`, `SchedulingInstance.lowestSlots`,
    `SchedulingInstance.lowestSlots_isPrefix`, `SchedulingInstance.toAssignmentInstance`,
    `SchedulingInstance.min_avgCompletionTime_eq_min_cost`,
    `SchedulingInstance.scheduling_reduction_iff`.
  * Section 5.3, non-complete bipartite graph (`\Cref{fig:noncomplete}`, lines 1272–1296):
    `restrictedLPPolytope`, `nonCompleteInst`, `nonCompleteAllowed`, `nonCompleteFracVec`,
    `nonCompleteInst_integral_ge_five`, `lpObj_nonCompleteFracVec`, `nonComplete_no_integral_opt`.
  * Section 5.3, partition matroid (`\Cref{fig:partition-matroid}`, `\Cref{tab:partition-matroid}`,
    lines 1298–1334): `partitionMatroidInst`, `IsPartitionMatroidSet`, `partitionMatroidLPPolytope`,
    `partitionMatroidInst_cost_zero_two`, `partitionMatroidInst_cost_zero_three`,
    `partitionMatroidInst_cost_one_two`, `partitionMatroidInst_cost_one_three`,
    `partitionMatroidInst_cost_ge_twentyThree`, `partitionMatroidFracVec`,
    `lpObj_partitionMatroidFracVec`, `partitionMatroid_no_integral_opt`.
  * Section 5.3, dual upgrading (`\Cref{fig:dual-upgrading}`, `\Cref{tab:dual-upgrading}`,
    lines 1335–1374): `DualUpgradeInstance`, `dualLPPolytope`, `dualLPObj`,
    `DualUpgradeInstance.dualMatchingObj`, `dualCounterexampleInst`, `dualChi1`, `dualChi2`,
    `dualFracVec`, `dualLPObj_dualChi1`, `dualLPObj_dualChi2`, `dualLPObj_dualFracVec`,
    `dualCounterexampleInst_integral_ge_113`, `dualUpgrading_no_integral_opt`.

## Formalization Notes

* In `main.tex` (Section 5.1, line 1188), the prose writes "except
  the `$m$` slots with the lowest cost" where **`$n$` slots** (`|I| = n` jobs; `$m$` is the number
  of machines on line 1153) is intended; for `m = 1 < 2 = n` (`1` unit-speed machine, `2` unit
  jobs, `k = 0`), keeping `1` slot gives rectangular cost `1 / 2` whereas every valid schedule has
  average completion time `3 / 2` (`singleMachineTwoJobs_rectCost_ne_avgCompletionTime`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Scheduling with upgrades on uniformly related machines -/

section SchedulingUpgrades

/-- An instance of scheduling with upgrades on uniformly related machines with finite job type `I`
and machine type `M`: normal processing times `p`, upgraded processing times `q` with `0 ≤ q ≤ p`,
strictly positive machine speeds `s`, and an upgrade budget `k ≤ Fintype.card I`. -/
@[ext]
structure SchedulingInstance (I M : Type*) [Fintype I] where
  /-- Regular processing time `p_i` of job `i`. -/
  p : I → ℝ
  /-- Upgraded processing time `q_i` of job `i`. -/
  q : I → ℝ
  /-- Processing speed `s_r` of machine `r`. -/
  s : M → ℝ
  /-- Maximum number `k` of upgraded jobs. -/
  k : ℕ
  /-- Upgraded processing times are nonnegative. -/
  q_nonneg : ∀ i, 0 ≤ q i
  /-- Upgraded processing times do not exceed regular processing times. -/
  q_le_p : ∀ i, q i ≤ p i
  /-- Machine speeds are strictly positive. -/
  s_pos : ∀ r, 0 < s r
  /-- The upgrade budget does not exceed the number of jobs. -/
  k_le_card : k ≤ Fintype.card I

variable {I M : Type*} [Fintype I]

/-- Regular processing times are nonnegative. -/
lemma SchedulingInstance.p_nonneg (sched : SchedulingInstance I M) (i : I) : 0 ≤ sched.p i := by
  exact (sched.q_nonneg i).trans (sched.q_le_p i)

/-- Effective processing time of job `i` when upgrading subset `A ⊆ I`: `q i` if `i ∈ A` and `p i`
otherwise. -/
def SchedulingInstance.procTime (sched : SchedulingInstance I M) [DecidableEq I]
    (A : Finset I) (i : I) : ℝ :=
  if i ∈ A then sched.q i else sched.p i

lemma SchedulingInstance.procTime_def (sched : SchedulingInstance I M) [DecidableEq I]
    (A : Finset I) (i : I) :
    sched.procTime A i = if i ∈ A then sched.q i else sched.p i := by rfl

@[simp]
lemma SchedulingInstance.procTime_of_mem (sched : SchedulingInstance I M) [DecidableEq I]
    {A : Finset I} {i : I} (hi : i ∈ A) : sched.procTime A i = sched.q i := by
  simp [procTime, hi]

@[simp]
lemma SchedulingInstance.procTime_of_notMem (sched : SchedulingInstance I M) [DecidableEq I]
    {A : Finset I} {i : I} (hi : i ∉ A) : sched.procTime A i = sched.p i := by
  simp [procTime, hi]

lemma SchedulingInstance.procTime_nonneg (sched : SchedulingInstance I M) [DecidableEq I]
    (A : Finset I) (i : I) : 0 ≤ sched.procTime A i := by
  by_cases hi : i ∈ A <;> simp [hi, sched.q_nonneg i, sched.p_nonneg i]

/-- Positional cost `(ℓ + 1) / (|I| * s_r)` of slot `(r, ℓ)` on machine `r`, where `ℓ = 0` denotes
the last job processed on machine `r` (delaying only itself), `ℓ = 1` the second-to-last job
(delaying `2` jobs), and `ℓ` the `(ℓ + 1)`-th-from-last job on machine `r`. -/
noncomputable def SchedulingInstance.slotWeight (sched : SchedulingInstance I M)
    (slot : M × Fin (Fintype.card I)) : ℝ :=
  (((slot.2 : ℕ) : ℝ) + 1) / ((Fintype.card I : ℝ) * sched.s slot.1)

lemma SchedulingInstance.slotWeight_def (sched : SchedulingInstance I M)
    (slot : M × Fin (Fintype.card I)) :
    sched.slotWeight slot =
      (((slot.2 : ℕ) : ℝ) + 1) / ((Fintype.card I : ℝ) * sched.s slot.1) := by rfl

lemma SchedulingInstance.slotWeight_nonneg (sched : SchedulingInstance I M)
    (slot : M × Fin (Fintype.card I)) : 0 ≤ sched.slotWeight slot := by
  rw [slotWeight_def]
  exact div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sched.s_pos slot.1).le)

lemma SchedulingInstance.slotWeight_strictMono_right (sched : SchedulingInstance I M)
    (r : M) {ℓ₁ ℓ₂ : Fin (Fintype.card I)} (hℓ : ℓ₁ < ℓ₂) :
    sched.slotWeight (r, ℓ₁) < sched.slotWeight (r, ℓ₂) := by
  rw [slotWeight_def, slotWeight_def]
  have hden : 0 < (Fintype.card I : ℝ) * sched.s r :=
    mul_pos (Nat.cast_pos.mpr (Fin.pos ℓ₁)) (sched.s_pos r)
  have hlt : ((ℓ₁ : ℕ) : ℝ) < ((ℓ₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hℓ
  exact div_lt_div_of_pos_right (by linarith) hden

/-- An injective assignment `φ : I ↪ M × Fin (Fintype.card I)` of jobs to machine-position slots
is a valid schedule if the occupied slots on every machine `r` form a downward-closed prefix. -/
def IsValidSchedule (φ : I ↪ M × Fin (Fintype.card I)) : Prop :=
  ∀ (r : M) {ℓ₁ ℓ₂ : Fin (Fintype.card I)}, ℓ₁ < ℓ₂ →
    (r, ℓ₂) ∈ Set.range φ → (r, ℓ₁) ∈ Set.range φ

@[simp]
lemma isValidSchedule_iff {φ : I ↪ M × Fin (Fintype.card I)} :
    IsValidSchedule φ ↔
      ∀ (r : M) {ℓ₁ ℓ₂ : Fin (Fintype.card I)}, ℓ₁ < ℓ₂ →
        (r, ℓ₂) ∈ Set.range φ → (r, ℓ₁) ∈ Set.range φ := by rfl

private lemma IsValidSchedule.mem_range_of_le {φ : I ↪ M × Fin (Fintype.card I)}
    (hφ : IsValidSchedule φ) {r : M} {ℓ₁ ℓ₂ : Fin (Fintype.card I)} (hle : ℓ₁ ≤ ℓ₂)
    (hmem : (r, ℓ₂) ∈ Set.range φ) : (r, ℓ₁) ∈ Set.range φ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hmem
  · exact hφ r hlt hmem

/-- Completion time of job `i` under upgrade set `A` and slot assignment `φ`: on machine `(φ i).1`,
job `i` waits for itself and all jobs `i'` assigned to slots `(φ i').2 ≥ (φ i).2`, divided by the
machine speed `s ((φ i).1)`. -/
noncomputable def SchedulingInstance.jobCompletionTime (sched : SchedulingInstance I M)
    [DecidableEq I] [DecidableEq M] (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)) (i : I) : ℝ :=
  (∑ i' ∈ Finset.univ.filter (fun i' : I ↦ (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2),
    sched.procTime A i') / sched.s (φ i).1

lemma SchedulingInstance.jobCompletionTime_def (sched : SchedulingInstance I M)
    [DecidableEq I] [DecidableEq M] (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)) (i : I) :
    sched.jobCompletionTime A φ i =
      (∑ i' ∈ Finset.univ.filter (fun i' : I ↦ (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2),
        sched.procTime A i') / sched.s (φ i).1 := by rfl

/-- Average completion time `(∑ i, jobCompletionTime A φ i) / |I|` across all jobs. -/
noncomputable def SchedulingInstance.avgCompletionTime (sched : SchedulingInstance I M)
    [DecidableEq I] [DecidableEq M] (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)) : ℝ :=
  (∑ i : I, sched.jobCompletionTime A φ i) / (Fintype.card I : ℝ)

lemma SchedulingInstance.avgCompletionTime_def (sched : SchedulingInstance I M)
    [DecidableEq I] [DecidableEq M] (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)) :
    sched.avgCompletionTime A φ =
      (∑ i : I, sched.jobCompletionTime A φ i) / (Fintype.card I : ℝ) := by rfl

private lemma card_delayed_jobs_eq [DecidableEq M] {φ : I ↪ M × Fin (Fintype.card I)}
    (hφ : IsValidSchedule φ) (i' : I) :
    (Finset.univ.filter (fun i : I ↦ (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2)).card =
      ((φ i').2 : ℕ) + 1 := by
  have h1 :
      (Finset.univ.filter (fun i : I ↦ (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2)).card =
        (Finset.univ.filter (fun ℓ : Fin (Fintype.card I) ↦ ℓ ≤ (φ i').2)).card := by
    refine Finset.card_bij (fun i _ ↦ (φ i).2)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ φ.injective (Prod.ext
        ((Finset.mem_filter.mp hi₁).2.1.symm.trans (Finset.mem_filter.mp hi₂).2.1) heq))
      fun ℓ hℓ ↦ ?_
    obtain ⟨i, hi⟩ := hφ.mem_range_of_le (Finset.mem_filter.mp hℓ).2 ⟨i', Prod.eta (φ i')⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (congrArg Prod.fst hi).symm, ?_⟩,
      congrArg Prod.snd hi⟩
    rw [congrArg Prod.snd hi]
    exact (Finset.mem_filter.mp hℓ).2
  have h2 :
      (Finset.univ.filter (fun ℓ : Fin (Fintype.card I) ↦ ℓ ≤ (φ i').2)).card =
        (Finset.range (((φ i').2 : ℕ) + 1)).card := by
    refine Finset.card_bij (fun ℓ _ ↦ (ℓ : ℕ))
      (fun ℓ hℓ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hℓ).2)))
      (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_
    have hle : m ≤ ((φ i').2 : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    exact ⟨⟨m, lt_of_le_of_lt hle (φ i').2.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hle⟩, rfl⟩
  rw [h1, h2, Finset.card_range]

/-- For every valid prefix-closed schedule `φ`, the average completion time equals the weighted sum
of effective job processing times against the positional slot weights `slotWeight (φ i)`. -/
theorem SchedulingInstance.avgCompletionTime_eq_sum_slotWeight (sched : SchedulingInstance I M)
    [DecidableEq I] [DecidableEq M] (A : Finset I) {φ : I ↪ M × Fin (Fintype.card I)}
    (hφ : IsValidSchedule φ) :
    sched.avgCompletionTime A φ = ∑ i : I, sched.procTime A i * sched.slotWeight (φ i) := by
  have hsum :
      ∑ i : I, sched.jobCompletionTime A φ i =
        ∑ i' : I, ((((φ i').2 : ℕ) : ℝ) + 1) * (sched.procTime A i' / sched.s (φ i').1) := by
    calc ∑ i : I, sched.jobCompletionTime A φ i
        = ∑ i : I, ∑ i' : I,
            if (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2 then
              sched.procTime A i' / sched.s (φ i').1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [jobCompletionTime_def, Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          split_ifs with h
          · rw [h.1]
          · rfl
      _ = ∑ i' : I, ∑ i : I,
            if (φ i').1 = (φ i).1 ∧ (φ i).2 ≤ (φ i').2 then
              sched.procTime A i' / sched.s (φ i').1 else 0 := Finset.sum_comm
      _ = ∑ i' : I, ((((φ i').2 : ℕ) : ℝ) + 1) * (sched.procTime A i' / sched.s (φ i').1) := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_delayed_jobs_eq hφ i']
          push_cast
          rfl
  rw [avgCompletionTime_def, hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [slotWeight_def]
  have hn : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i'⟩).ne'
  have hs : sched.s (φ i').1 ≠ 0 := (sched.s_pos (φ i').1).ne'
  field_simp

private noncomputable def slotSortEquiv (sched : SchedulingInstance I M) [Fintype M] :
    Fin (Fintype.card (M × Fin (Fintype.card I))) ≃ M × Fin (Fintype.card I) :=
  Classical.choose (exists_monotone_equiv sched.slotWeight)

private lemma monotone_slotSortEquiv (sched : SchedulingInstance I M) [Fintype M] :
    Monotone (sched.slotWeight ∘ slotSortEquiv sched) :=
  Classical.choose_spec (exists_monotone_equiv sched.slotWeight)

private lemma card_jobs_le_card_slots [Fintype M] [Nonempty M] :
    Fintype.card I ≤ Fintype.card (M × Fin (Fintype.card I)) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

private noncomputable def lowestSlotEmb (sched : SchedulingInstance I M) [Fintype M] [Nonempty M] :
    Fin (Fintype.card I) ↪ M × Fin (Fintype.card I) :=
  ⟨fun idx ↦ slotSortEquiv sched ⟨idx.1, lt_of_lt_of_le idx.2 card_jobs_le_card_slots⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj ((slotSortEquiv sched).injective h))⟩

/-- The `|I|` machine-position slots of smallest `slotWeight`, chosen as the first `|I|` slots in a
non-decreasing enumeration of `M × Fin (Fintype.card I)`. -/
noncomputable def SchedulingInstance.lowestSlots (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] : Finset (M × Fin (Fintype.card I)) :=
  Finset.univ.map (lowestSlotEmb sched)

@[simp]
lemma SchedulingInstance.card_lowestSlots (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] : sched.lowestSlots.card = Fintype.card I := by
  simp [lowestSlots]

lemma SchedulingInstance.fintypeCard_lowestSlots (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] : Fintype.card sched.lowestSlots = Fintype.card I := by
  rw [Fintype.card_coe, sched.card_lowestSlots]

private lemma mem_lowestSlots_iff (sched : SchedulingInstance I M) [Fintype M] [Nonempty M]
    (slot : M × Fin (Fintype.card I)) :
    slot ∈ sched.lowestSlots ↔
      (((slotSortEquiv sched).symm slot : Fin _) : ℕ) < Fintype.card I := by
  rw [SchedulingInstance.lowestSlots, Finset.mem_map]
  constructor
  · rintro ⟨idx, _, rfl⟩
    change (((slotSortEquiv sched).symm (slotSortEquiv sched ⟨idx.1, _⟩) : Fin _) : ℕ) <
      Fintype.card I
    rw [(slotSortEquiv sched).symm_apply_apply]
    exact idx.2
  · intro hk
    let k := (slotSortEquiv sched).symm slot
    exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, (slotSortEquiv sched).apply_symm_apply slot⟩

/-- The `|I|` lowest-cost slots form a downward-closed prefix on every machine `r`: if `(r, ℓ₂)`
lies in `sched.lowestSlots` and `ℓ₁ < ℓ₂`, then `(r, ℓ₁)` also lies in `sched.lowestSlots`. -/
theorem SchedulingInstance.lowestSlots_isPrefix (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] (r : M) {ℓ₁ ℓ₂ : Fin (Fintype.card I)} (hℓ : ℓ₁ < ℓ₂)
    (hmem : (r, ℓ₂) ∈ sched.lowestSlots) : (r, ℓ₁) ∈ sched.lowestSlots := by
  rw [mem_lowestSlots_iff] at hmem ⊢
  have hlt_wt : sched.slotWeight (r, ℓ₁) < sched.slotWeight (r, ℓ₂) :=
    sched.slotWeight_strictMono_right r hℓ
  have hidx_lt : (slotSortEquiv sched).symm (r, ℓ₁) < (slotSortEquiv sched).symm (r, ℓ₂) := by
    by_contra hge
    have hwt_le := monotone_slotSortEquiv sched (not_lt.mp hge)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hwt_le
    exact hlt_wt.not_ge hwt_le
  exact lt_trans (Fin.lt_def.mp hidx_lt) hmem

/-- Balanced multiplicative assignment instance associated to `sched`, with jobs `I` as suppliers
(`b = q`, `c = p`), the `|I|` lowest-weight slots `sched.lowestSlots` as customers
(`d = slotWeight`), and upgrade budget `k`. -/
noncomputable def SchedulingInstance.toAssignmentInstance (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] : AssignmentInstance I sched.lowestSlots where
  b := sched.q
  c := sched.p
  d := fun slot ↦ sched.slotWeight slot.1
  k := sched.k
  b_nonneg := sched.q_nonneg
  b_le_c := sched.q_le_p
  d_nonneg := fun slot ↦ sched.slotWeight_nonneg slot.1
  k_le_card := sched.k_le_card

@[simp]
lemma SchedulingInstance.toAssignmentInstance_effCost (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] (A : Finset I) (i : I) :
    sched.toAssignmentInstance.effCost A i = sched.procTime A i := by
  by_cases hi : i ∈ A <;> simp [toAssignmentInstance, hi]

/-- Slot-assignment embedding `I ↪ M × Fin (Fintype.card I)` induced by a perfect matching
`M_bij : I ≃ sched.lowestSlots`. -/
def SchedulingInstance.scheduleOfMatching (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] (M_bij : I ≃ sched.lowestSlots) : I ↪ M × Fin (Fintype.card I) :=
  ⟨fun i ↦ (M_bij i).1, fun _ _ h ↦ M_bij.injective (Subtype.ext h)⟩

@[simp]
lemma SchedulingInstance.scheduleOfMatching_apply (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] (M_bij : I ≃ sched.lowestSlots) (i : I) :
    sched.scheduleOfMatching M_bij i = (M_bij i).1 := by rfl

/-- Every bijection `M_bij : I ≃ sched.lowestSlots` induces a valid prefix-closed schedule. -/
theorem SchedulingInstance.isValidSchedule_scheduleOfMatching (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] (M_bij : I ≃ sched.lowestSlots) :
    IsValidSchedule (sched.scheduleOfMatching M_bij) := by
  intro r ℓ₁ ℓ₂ hℓ ⟨i, hi⟩
  have hmem₂ : (r, ℓ₂) ∈ sched.lowestSlots := hi ▸ (M_bij i).2
  have hmem₁ : (r, ℓ₁) ∈ sched.lowestSlots := sched.lowestSlots_isPrefix r hℓ hmem₂
  exact ⟨M_bij.symm ⟨(r, ℓ₁), hmem₁⟩, by simp⟩

/-- The average completion time of the schedule induced by `M_bij : I ≃ sched.lowestSlots` equals
the multiplicative assignment objective `sched.toAssignmentInstance.matchingObj A M_bij`. -/
theorem SchedulingInstance.avgCompletionTime_scheduleOfMatching (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] [DecidableEq M] (A : Finset I)
    (M_bij : I ≃ sched.lowestSlots) :
    sched.avgCompletionTime A (sched.scheduleOfMatching M_bij) =
      sched.toAssignmentInstance.matchingObj A M_bij := by
  rw [sched.avgCompletionTime_eq_sum_slotWeight A (sched.isValidSchedule_scheduleOfMatching M_bij),
    AssignmentInstance.matchingObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sched.toAssignmentInstance_effCost]; rfl

/-- For every injective slot assignment `φ : I ↪ M × Fin (Fintype.card I)` and upgrade subset `A`,
the optimal assignment cost on `sched.lowestSlots` is at most the weighted slot sum of `φ`. -/
theorem SchedulingInstance.cost_le_sum_slotWeight (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)) :
    sched.toAssignmentInstance.cost A ≤ ∑ i : I, sched.procTime A i * sched.slotWeight (φ i) := by
  classical
  have hcard : Fintype.card I ≤ Fintype.card (M × Fin (Fintype.card I)) :=
    card_jobs_le_card_slots
  let instDual : AssignmentInstance (M × Fin (Fintype.card I)) I :=
    { b := sched.slotWeight, c := sched.slotWeight, d := sched.procTime A, k := 0
      b_nonneg := sched.slotWeight_nonneg, b_le_c := fun _ ↦ le_rfl
      d_nonneg := sched.procTime_nonneg A, k_le_card := Nat.zero_le _ }
  obtain ⟨τI, hτI⟩ := exists_antitone_equiv (sched.procTime A)
  have hσ : Monotone (instDual.effCost ∅ ∘ slotSortEquiv sched) := fun a b hab ↦ by
    change instDual.effCost ∅ (slotSortEquiv sched a) ≤ instDual.effCost ∅ (slotSortEquiv sched b)
    rw [instDual.effCost_of_notMem (Finset.notMem_empty _),
      instDual.effCost_of_notMem (Finset.notMem_empty _)]
    exact monotone_slotSortEquiv sched hab
  have hgreedy := greedyEmbedding_isMin instDual hcard ∅ (slotSortEquiv sched) τI hσ hτI
  let emb := lowestSlotEmb sched
  let π₀ : I ↪ M × Fin (Fintype.card I) := τI.symm.toEmbedding.trans emb
  let embEquiv : Fin (Fintype.card I) ≃ sched.lowestSlots :=
    { toFun := fun idx ↦ ⟨emb idx, Finset.mem_map.mpr ⟨idx, Finset.mem_univ idx, rfl⟩⟩
      invFun := fun slot ↦ Classical.choose (Finset.mem_map.mp slot.2)
      left_inv := fun idx ↦ emb.injective
        (Classical.choose_spec (Finset.mem_map.mp
          (Finset.mem_map.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))).2
      right_inv := fun slot ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp slot.2)).2 }
  let M_bij : I ≃ sched.lowestSlots := τI.symm.trans embEquiv
  calc sched.toAssignmentInstance.cost A
      ≤ sched.toAssignmentInstance.matchingObj A M_bij :=
        sched.toAssignmentInstance.cost_le A M_bij
    _ = instDual.rectAssignmentObj ∅ π₀ := by
        rw [AssignmentInstance.matchingObj_def, AssignmentInstance.rectAssignmentObj_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sched.toAssignmentInstance_effCost, instDual.effCost_of_notMem (Finset.notMem_empty _)]
        exact mul_comm _ _
    _ = instDual.rectCost ∅ := hgreedy
    _ ≤ instDual.rectAssignmentObj ∅ φ := instDual.rectCost_le ∅ φ
    _ = ∑ i : I, sched.procTime A i * sched.slotWeight (φ i) := by
        rw [AssignmentInstance.rectAssignmentObj_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [instDual.effCost_of_notMem (Finset.notMem_empty _)]
        exact mul_comm _ _

/-- Every valid schedule `φ` has average completion time at least
`sched.toAssignmentInstance.cost A`. -/
theorem SchedulingInstance.cost_le_avgCompletionTime (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] [DecidableEq M] (A : Finset I)
    {φ : I ↪ M × Fin (Fintype.card I)} (hφ : IsValidSchedule φ) :
    sched.toAssignmentInstance.cost A ≤ sched.avgCompletionTime A φ := by
  rw [sched.avgCompletionTime_eq_sum_slotWeight A hφ]
  exact sched.cost_le_sum_slotWeight A φ

/-- For every upgrade subset `A ⊆ I`, there exists a valid schedule achieving average completion
time equal to `sched.toAssignmentInstance.cost A`, and no valid schedule achieves a smaller average
completion time. -/
theorem SchedulingInstance.min_avgCompletionTime_eq_min_cost (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] [DecidableEq M] (A : Finset I) :
    ∃ φ : I ↪ M × Fin (Fintype.card I),
      IsValidSchedule φ ∧
      sched.avgCompletionTime A φ = sched.toAssignmentInstance.cost A ∧
      ∀ φ' : I ↪ M × Fin (Fintype.card I), IsValidSchedule φ' →
        sched.avgCompletionTime A φ ≤ sched.avgCompletionTime A φ' := by
  obtain ⟨M_bij, hM⟩ :=
    sched.toAssignmentInstance.exists_matchingObj_eq_cost sched.fintypeCard_lowestSlots.symm A
  refine ⟨sched.scheduleOfMatching M_bij, sched.isValidSchedule_scheduleOfMatching M_bij, ?_,
    fun φ' hφ' ↦ ?_⟩
  · rw [sched.avgCompletionTime_scheduleOfMatching, hM]
  · rw [sched.avgCompletionTime_scheduleOfMatching, hM]
    exact sched.cost_le_avgCompletionTime A hφ'

/-- Exact two-way reduction between scheduling with upgrades on uniformly related machines and the
balanced multiplicative assignment instance `sched.toAssignmentInstance`. -/
theorem SchedulingInstance.scheduling_reduction_iff (sched : SchedulingInstance I M)
    [Fintype M] [Nonempty M] [DecidableEq I] [DecidableEq M] (v : ℝ) :
    (∃ (A : Finset I) (φ : I ↪ M × Fin (Fintype.card I)),
        A.card ≤ sched.k ∧ IsValidSchedule φ ∧ sched.avgCompletionTime A φ ≤ v) ↔
      ∃ A : Finset I, A.card ≤ sched.toAssignmentInstance.k ∧
        sched.toAssignmentInstance.cost A ≤ v := by
  constructor
  · rintro ⟨A, φ, hA, hφ, hv⟩
    exact ⟨A, hA, (sched.cost_le_avgCompletionTime A hφ).trans hv⟩
  · rintro ⟨A, hA, hv⟩
    obtain ⟨φ, hφ, heq, _⟩ := sched.min_avgCompletionTime_eq_min_cost A
    exact ⟨A, φ, hA, hφ, heq.trans_le hv⟩

/-! ### Counterexample to keeping `m` slots instead of `n` slots (`m = 1 < 2 = n`) -/

/-- Concrete scheduling instance with `n = 2` unit-length jobs on `m = 1` unit-speed machine and
upgrade budget `k = 0`. -/
def singleMachineTwoJobsSched : SchedulingInstance (Fin 2) Unit where
  p := ![1, 1]
  q := ![1, 1]
  s := fun _ ↦ 1
  k := 0
  q_nonneg := fun i ↦ by fin_cases i <;> norm_num
  q_le_p := fun i ↦ by fin_cases i <;> norm_num
  s_pos := fun _ ↦ zero_lt_one
  k_le_card := Nat.zero_le _

/-- Rectangular assignment instance obtained by keeping only `m = 1` lowest-weight slot (of weight
`1 / 2`) for `singleMachineTwoJobsSched`. -/
noncomputable def singleMachineTwoJobsOneSlotInst : AssignmentInstance (Fin 2) (Fin 1) where
  b := ![1, 1]
  c := ![1, 1]
  d := fun _ ↦ singleMachineTwoJobsSched.slotWeight ((), 0)
  k := 0
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun _ ↦ singleMachineTwoJobsSched.slotWeight_nonneg ((), 0)
  k_le_card := Nat.zero_le _

/-- Inhabitation witness confirming that `singleMachineTwoJobsSched` admits a valid schedule. -/
lemma exists_isValidSchedule_singleMachineTwoJobsSched :
    ∃ φ : Fin 2 ↪ Unit × Fin 2, IsValidSchedule φ := by
  exact ⟨⟨fun i ↦ ((), i), fun _ _ h ↦ (Prod.mk.inj h).2⟩, fun _ ℓ₁ _ _ _ ↦ ⟨ℓ₁, rfl⟩⟩

/-- Keeping `m = 1` slot instead of `n = 2` slots yields rectangular assignment cost `1 / 2`,
which differs from the average completion time `3 / 2` of every valid schedule of the `2` jobs on
`1` machine. -/
theorem singleMachineTwoJobs_rectCost_ne_avgCompletionTime
    (φ : Fin 2 ↪ Unit × Fin 2) (hφ : IsValidSchedule φ) :
    singleMachineTwoJobsOneSlotInst.rectCost ∅ ≠
      singleMachineTwoJobsSched.avgCompletionTime ∅ φ := by
  have hrect : singleMachineTwoJobsOneSlotInst.rectCost ∅ = 1 / 2 := by
    obtain ⟨π, hπ⟩ := singleMachineTwoJobsOneSlotInst.exists_rectAssignmentObj_eq_rectCost
      (by decide) ∅
    rw [← hπ, AssignmentInstance.rectAssignmentObj_def, Fin.sum_univ_one,
      singleMachineTwoJobsOneSlotInst.effCost_of_notMem (Finset.notMem_empty _)]
    generalize hj : π 0 = j
    have hc : singleMachineTwoJobsOneSlotInst.c j = 1 := by
      fin_cases j <;> simp [singleMachineTwoJobsOneSlotInst]
    rw [hc]
    simp [singleMachineTwoJobsOneSlotInst, SchedulingInstance.slotWeight_def,
      singleMachineTwoJobsSched]
  have havg : singleMachineTwoJobsSched.avgCompletionTime ∅ φ = 3 / 2 := by
    rw [singleMachineTwoJobsSched.avgCompletionTime_eq_sum_slotWeight ∅ hφ]
    have hproc : ∀ i : Fin 2, singleMachineTwoJobsSched.procTime ∅ i = 1 := fun i ↦ by
      fin_cases i <;> simp [singleMachineTwoJobsSched]
    simp_rw [hproc, one_mul]
    rw [Fin.sum_univ_two, SchedulingInstance.slotWeight_def, SchedulingInstance.slotWeight_def]
    have hne2 : (φ 0).2 ≠ (φ 1).2 := fun h ↦
      absurd (φ.injective (Prod.ext (Subsingleton.elim _ _) h)) (by decide)
    generalize hl0 : (φ 0).2 = l0
    generalize hl1 : (φ 1).2 = l1
    rw [hl0, hl1] at hne2
    fin_cases l0 <;> fin_cases l1 <;> simp_all [singleMachineTwoJobsSched] <;> norm_num
  rw [hrect, havg]
  norm_num

end SchedulingUpgrades

/-! ### Integrality counterexample 1: Non-complete bipartite graph -/

section NonCompleteCounterexample

/-- Restricted LP polytope for a bipartite admissibility relation `R : I → J → Prop`, requiring
zero weight on both red and blue copies of every forbidden pair `(i, j)`. -/
def restrictedLPPolytope {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) (R : I → J → Prop) : Set (AssignEdge I J → ℝ) :=
  {z ∈ lpPolytope inst | ∀ i j, ¬ R i j → z (redEdge i j) = 0 ∧ z (blueEdge i j) = 0}

@[simp]
lemma mem_restrictedLPPolytope_iff {I J : Type*} [Fintype I] [Fintype J]
    {inst : AssignmentInstance I J} {R : I → J → Prop} {z : AssignEdge I J → ℝ} :
    z ∈ restrictedLPPolytope inst R ↔
      z ∈ lpPolytope inst ∧ ∀ i j, ¬ R i j → z (redEdge i j) = 0 ∧ z (blueEdge i j) = 0 := by rfl

/-- Every allowed perfect matching `M` and feasible upgrade set `A` embeds via `chiMatching A M`
into `restrictedLPPolytope inst R`. -/
lemma chiMatching_mem_restrictedLPPolytope {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (inst : AssignmentInstance I J) {R : I → J → Prop}
    {A : Finset I} {M : I ≃ J} (hA : A.card ≤ inst.k)
    (hM : BipartiteAssignment.IsPerfectMatching R M) :
    chiMatching A M ∈ restrictedLPPolytope inst R := by
  rw [mem_restrictedLPPolytope_iff]
  refine ⟨(chiMatching_mem_lpPolytope_iff inst A M).mpr hA, fun i j hnotR ↦ ?_⟩
  have hj : j ≠ M i := fun h ↦ hnotR (h ▸ (BipartiteAssignment.isPerfectMatching_iff R M).mp hM i)
  simp [hj]

/-- Every `{0, 1}`-integral feasible point of `restrictedLPPolytope inst R` has the form
`chiMatching A M` for some `A` with `A.card ≤ inst.k` and `M` satisfying
`BipartiteAssignment.IsPerfectMatching R M`. -/
theorem exists_chiMatching_of_mem_restrictedLPPolytope {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {inst : AssignmentInstance I J} {R : I → J → Prop}
    {z : AssignEdge I J → ℝ} (hz : z ∈ restrictedLPPolytope inst R) (hint : isIntegralVec z) :
    ∃ (A : Finset I) (M : I ≃ J),
      A.card ≤ inst.k ∧ BipartiteAssignment.IsPerfectMatching R M ∧ z = chiMatching A M := by
  rw [mem_restrictedLPPolytope_iff] at hz
  obtain ⟨A, M, rfl⟩ := exists_chiMatching_of_isIntegralVec (mem_lpPolytope_iff.mp hz.1).1 hint
  refine ⟨A, M, (chiMatching_mem_lpPolytope_iff inst A M).mp hz.1, ?_, rfl⟩
  rw [BipartiteAssignment.isPerfectMatching_iff]
  intro i
  by_contra hnotR
  have hzero := hz.2 i (M i) hnotR
  by_cases hi : i ∈ A
  · have h1 : chiMatching A M (redEdge i (M i)) = 1 := by simp [hi]
    linarith [hzero.1]
  · have h1 : chiMatching A M (blueEdge i (M i)) = 1 := by simp [hi]
    linarith [hzero.2]

/-- Concrete `3 × 3` multiplicative assignment instance with `b = ![0, 2, 2]`, `c = ![1, 5, 2]`,
`d = ![3, 1, 0]`, and upgrade budget `k = 1`. -/
def nonCompleteInst : AssignmentInstance (Fin 3) (Fin 3) where
  b := ![0, 2, 2]
  c := ![1, 5, 2]
  d := ![3, 1, 0]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- Admissibility relation on `Fin 3 × Fin 3` forbidding only the edge from supplier `2` to
customer `1`. -/
def nonCompleteAllowed (i j : Fin 3) : Prop := ¬ (i = 2 ∧ j = 1)

@[simp]
lemma nonCompleteAllowed_iff (i j : Fin 3) : nonCompleteAllowed i j ↔ ¬ (i = 2 ∧ j = 1) := by rfl

/-- Upgrading supplier `0` with the identity matching `Equiv.refl (Fin 3)` is an allowed integral
solution achieving objective `5`. -/
theorem nonComplete_opt_integral_eq_five :
    BipartiteAssignment.IsPerfectMatching nonCompleteAllowed (Equiv.refl (Fin 3)) ∧
      nonCompleteInst.matchingObj ({0} : Finset (Fin 3)) (Equiv.refl (Fin 3)) = 5 := by
  refine ⟨?_, ?_⟩
  · rw [BipartiteAssignment.isPerfectMatching_iff]
    intro i
    fin_cases i <;> simp [nonCompleteAllowed_iff]
  · rw [AssignmentInstance.matchingObj_def, Fin.sum_univ_three]
    simp [nonCompleteInst]

/-- Every allowed integral solution `(A, M)` with `A.card ≤ 1` and
`BipartiteAssignment.IsPerfectMatching nonCompleteAllowed M` has cost at least `5`. -/
theorem nonCompleteInst_integral_ge_five (A : Finset (Fin 3)) (M : Fin 3 ≃ Fin 3)
    (hA : A.card ≤ nonCompleteInst.k)
    (hM : BipartiteAssignment.IsPerfectMatching nonCompleteAllowed M) :
    5 ≤ nonCompleteInst.matchingObj A M := by
  have hsingle : ∃ a : Fin 3, A ⊆ {a} := by
    change A.card ≤ 1 at hA
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · exact ⟨0, (Finset.card_eq_zero.mp h0) ▸ Finset.empty_subset _⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hA hpos)
      exact ⟨a, Finset.Subset.refl _⟩
  obtain ⟨a, ha⟩ := hsingle
  have hmono : nonCompleteInst.matchingObj {a} M ≤ nonCompleteInst.matchingObj A M := by
    rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (nonCompleteInst.effCost_le_of_subset ha i)
        (nonCompleteInst.d_nonneg (M i))
  suffices h5 : 5 ≤ nonCompleteInst.matchingObj {a} M from h5.trans hmono
  have hM2_ne : M 2 ≠ 1 := fun h1 ↦
    (BipartiteAssignment.isPerfectMatching_iff nonCompleteAllowed M).mp hM 2 ⟨rfl, h1⟩
  have h01 : M 0 ≠ M 1 := fun h ↦ absurd (M.injective h) (by decide)
  have h02 : M 0 ≠ M 2 := fun h ↦ absurd (M.injective h) (by decide)
  have h12 : M 1 ≠ M 2 := fun h ↦ absurd (M.injective h) (by decide)
  rw [AssignmentInstance.matchingObj_def, Fin.sum_univ_three]
  generalize hm0 : M 0 = m0
  generalize hm1 : M 1 = m1
  generalize hm2 : M 2 = m2
  rw [hm0] at h01 h02
  rw [hm1] at h01 h12
  rw [hm2] at h02 h12 hM2_ne
  fin_cases a <;> fin_cases m2 <;> fin_cases m0 <;> fin_cases m1 <;>
    simp_all [nonCompleteInst] <;> norm_num

/-- Half-integral vector on `Fin 3 × Fin 3` assigning weight `1 / 2` to red edges `(0, 0)`,
`(1, 1)` and blue edges `(0, 1)`, `(1, 2)`, `(2, 0)`, `(2, 2)`, and `0` elsewhere. -/
noncomputable def nonCompleteFracVec : AssignEdge (Fin 3) (Fin 3) → ℝ
  | Sum.inl (0, 0) => 1 / 2
  | Sum.inr (0, 1) => 1 / 2
  | Sum.inl (1, 1) => 1 / 2
  | Sum.inr (1, 2) => 1 / 2
  | Sum.inr (2, 0) => 1 / 2
  | Sum.inr (2, 2) => 1 / 2
  | _ => 0

/-- `nonCompleteFracVec` belongs to the restricted LP polytope of `nonCompleteInst`. -/
theorem nonCompleteFracVec_mem_restrictedLPPolytope :
    nonCompleteFracVec ∈ restrictedLPPolytope nonCompleteInst nonCompleteAllowed := by
  rw [mem_restrictedLPPolytope_iff, mem_lpPolytope_iff, mem_matchingPolytope_iff, redWeight_def]
  refine ⟨⟨⟨fun e ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩, fun i j hnot ↦ ?_⟩
  · rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;> simp [nonCompleteFracVec]
  · fin_cases j <;> simp [nonCompleteFracVec, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> simp [nonCompleteFracVec, Fin.sum_univ_three] <;> norm_num
  · simp [nonCompleteFracVec, nonCompleteInst, Fin.sum_univ_three]
    norm_num
  · simp only [nonCompleteAllowed_iff, Classical.not_not] at hnot
    rcases hnot with ⟨rfl, rfl⟩
    simp [nonCompleteFracVec]

/-- The half-integral vector `nonCompleteFracVec` achieves LP objective `9 / 2`. -/
theorem lpObj_nonCompleteFracVec : lpObj nonCompleteInst nonCompleteFracVec = 9 / 2 := by
  rw [lpObj_def]
  simp [nonCompleteInst, nonCompleteFracVec, Fin.sum_univ_three]
  norm_num

/-- Strict integrality gap for non-complete bipartite graphs: `nonCompleteFracVec` is feasible in
`restrictedLPPolytope nonCompleteInst nonCompleteAllowed` and achieves strictly smaller LP objective
(`9 / 2`) than every `{0, 1}`-integral feasible solution (`≥ 5`). -/
theorem nonComplete_no_integral_opt {z : AssignEdge (Fin 3) (Fin 3) → ℝ}
    (hz : z ∈ restrictedLPPolytope nonCompleteInst nonCompleteAllowed)
    (hint : isIntegralVec z) :
    lpObj nonCompleteInst nonCompleteFracVec < lpObj nonCompleteInst z := by
  obtain ⟨A, M, hA, hM, rfl⟩ := exists_chiMatching_of_mem_restrictedLPPolytope hz hint
  rw [lpObj_nonCompleteFracVec, lpObj_chiMatching]
  linarith [nonCompleteInst_integral_ge_five A M hA hM]

end NonCompleteCounterexample

/-! ### Integrality counterexample 2: Partition matroid on suppliers -/

section PartitionMatroidCounterexample

/-- Concrete `4 × 4` multiplicative assignment instance with `b = ![9 / 10, 2, 2, 3]`,
`c = ![2, 5, 3, 5]`, `d = ![4, 3, 2, 1]`, and upgrade budget `k = 2`. -/
noncomputable def partitionMatroidInst : AssignmentInstance (Fin 4) (Fin 4) where
  b := ![9 / 10, 2, 2, 3]
  c := ![2, 5, 3, 5]
  d := ![4, 3, 2, 1]
  k := 2
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- First supplier group `{0, 1}` in the partition-matroid counterexample. -/
def partitionGroup1 : Finset (Fin 4) := {0, 1}

/-- Second supplier group `{2, 3}` in the partition-matroid counterexample. -/
def partitionGroup2 : Finset (Fin 4) := {2, 3}

/-- Partition-matroid feasibility predicate allowing at most one upgraded supplier in `{0, 1}` and
at most one upgraded supplier in `{2, 3}`. -/
def IsPartitionMatroidSet (A : Finset (Fin 4)) : Prop :=
  (A ∩ partitionGroup1).card ≤ 1 ∧ (A ∩ partitionGroup2).card ≤ 1

@[simp]
lemma isPartitionMatroidSet_iff {A : Finset (Fin 4)} :
    IsPartitionMatroidSet A ↔
      (A ∩ partitionGroup1).card ≤ 1 ∧ (A ∩ partitionGroup2).card ≤ 1 := by rfl

/-- Partition-matroid LP relaxation polytope on `Fin 4 × Fin 4`, imposing red-edge weight at most
`1` on each supplier group `partitionGroup1` and `partitionGroup2`. -/
def partitionMatroidLPPolytope : Set (AssignEdge (Fin 4) (Fin 4) → ℝ) :=
  {z ∈ matchingPolytope (Fin 4) (Fin 4) |
    (∑ i ∈ partitionGroup1, ∑ j : Fin 4, z (redEdge i j) ≤ 1) ∧
    (∑ i ∈ partitionGroup2, ∑ j : Fin 4, z (redEdge i j) ≤ 1)}

@[simp]
lemma mem_partitionMatroidLPPolytope_iff {z : AssignEdge (Fin 4) (Fin 4) → ℝ} :
    z ∈ partitionMatroidLPPolytope ↔
      z ∈ matchingPolytope (Fin 4) (Fin 4) ∧
        (∑ i ∈ partitionGroup1, ∑ j : Fin 4, z (redEdge i j) ≤ 1) ∧
        (∑ i ∈ partitionGroup2, ∑ j : Fin 4, z (redEdge i j) ≤ 1) := by rfl

/-- Every `{0, 1}`-integral point of `partitionMatroidLPPolytope` is `chiMatching A M` for a
partition-feasible supplier subset `A` and a bijection `M : Fin 4 ≃ Fin 4`. -/
theorem exists_chiMatching_of_mem_partitionMatroidLPPolytope
    {z : AssignEdge (Fin 4) (Fin 4) → ℝ}
    (hz : z ∈ partitionMatroidLPPolytope) (hint : isIntegralVec z) :
    ∃ (A : Finset (Fin 4)) (M : Fin 4 ≃ Fin 4),
      IsPartitionMatroidSet A ∧ z = chiMatching A M := by
  obtain ⟨A, M, rfl⟩ := exists_chiMatching_of_isIntegralVec hz.1 hint
  refine ⟨A, M, ?_, rfl⟩
  have hgrp : ∀ G : Finset (Fin 4),
      ∑ i ∈ G, ∑ j : Fin 4, chiMatching A M (redEdge i j) = ((A ∩ G).card : ℝ) := fun G ↦ by
    calc ∑ i ∈ G, ∑ j : Fin 4, chiMatching A M (redEdge i j)
        = ∑ i ∈ G, (if i ∈ A then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ A <;> simp [hi]
      _ = ((A ∩ G).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [isPartitionMatroidSet_iff]
  have h1 := hz.2.1
  have h2 := hz.2.2
  rw [hgrp partitionGroup1] at h1
  rw [hgrp partitionGroup2] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma antitone_partitionMatroid_d :
    Antitone (partitionMatroidInst.d ∘ Equiv.refl (Fin 4)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [partitionMatroidInst] <;> norm_num

private lemma partitionMatroid_cost_eq_of_sorted (A : Finset (Fin 4)) (σ : Fin 4 ≃ Fin 4)
    (hσ : Monotone (partitionMatroidInst.effCost A ∘ σ)) :
    partitionMatroidInst.cost A = partitionMatroidInst.matchingObj A σ.symm := by
  have hopt := optMatching_of_sorted partitionMatroidInst rfl A σ (Equiv.refl (Fin 4))
    hσ antitone_partitionMatroid_d
  rw [← hopt, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Upgrading suppliers `{0, 2}` has optimal matching cost `123 / 5` (`24.6`). -/
theorem partitionMatroidInst_cost_zero_two :
    partitionMatroidInst.cost ({0, 2} : Finset (Fin 4)) = 123 / 5 := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 1 2
  have hσ : Monotone (partitionMatroidInst.effCost ({0, 2} : Finset (Fin 4)) ∘ σ) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [σ, Equiv.swap_apply_def, partitionMatroidInst] <;> norm_num
  rw [partitionMatroid_cost_eq_of_sorted _ σ hσ, AssignmentInstance.matchingObj_def,
    Fin.sum_univ_four]
  simp [σ, Equiv.swap_apply_def, partitionMatroidInst]
  norm_num

/-- Upgrading suppliers `{0, 3}` has optimal matching cost `118 / 5` (`23.6`). -/
theorem partitionMatroidInst_cost_zero_three :
    partitionMatroidInst.cost ({0, 3} : Finset (Fin 4)) = 118 / 5 := by
  let σ : Fin 4 ≃ Fin 4 := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)
  have hσ : Monotone (partitionMatroidInst.effCost ({0, 3} : Finset (Fin 4)) ∘ σ) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [σ, Equiv.swap_apply_def, partitionMatroidInst] <;> norm_num
  rw [partitionMatroid_cost_eq_of_sorted _ σ hσ, AssignmentInstance.matchingObj_def,
    Fin.sum_univ_four]
  simp [σ, Equiv.swap_apply_def, partitionMatroidInst]
  norm_num

/-- Upgrading suppliers `{1, 2}` has optimal matching cost `23`. -/
theorem partitionMatroidInst_cost_one_two :
    partitionMatroidInst.cost ({1, 2} : Finset (Fin 4)) = 23 := by
  have hσ :
      Monotone (partitionMatroidInst.effCost ({1, 2} : Finset (Fin 4)) ∘ Equiv.refl (Fin 4)) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [partitionMatroidInst] <;> norm_num
  rw [partitionMatroid_cost_eq_of_sorted _ (Equiv.refl (Fin 4)) hσ,
    AssignmentInstance.matchingObj_def, Fin.sum_univ_four]
  simp [partitionMatroidInst]
  norm_num

/-- Upgrading suppliers `{1, 3}` has optimal matching cost `23`. -/
theorem partitionMatroidInst_cost_one_three :
    partitionMatroidInst.cost ({1, 3} : Finset (Fin 4)) = 23 := by
  have hσ :
      Monotone (partitionMatroidInst.effCost ({1, 3} : Finset (Fin 4)) ∘ Equiv.refl (Fin 4)) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [partitionMatroidInst] <;> norm_num
  rw [partitionMatroid_cost_eq_of_sorted _ (Equiv.refl (Fin 4)) hσ,
    AssignmentInstance.matchingObj_def, Fin.sum_univ_four]
  simp [partitionMatroidInst]
  norm_num

/-- Every partition-feasible supplier subset `A` satisfies `23 ≤ partitionMatroidInst.cost A`. -/
theorem partitionMatroidInst_cost_ge_twentyThree {A : Finset (Fin 4)}
    (hA : IsPartitionMatroidSet A) : 23 ≤ partitionMatroidInst.cost A := by
  have hnot01 : ¬ ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ A) := by
    rintro ⟨h0, h1⟩
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ A ∩ partitionGroup1 := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [partitionGroup1, h0, h1]
    have hcard := Finset.card_le_card hsub
    have hle1 := hA.1
    simp at hcard
    omega
  have hnot23 : ¬ ((2 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A) := by
    rintro ⟨h2, h3⟩
    have hsub : ({2, 3} : Finset (Fin 4)) ⊆ A ∩ partitionGroup2 := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [partitionGroup2, h2, h3]
    have hcard := Finset.card_le_card hsub
    have hle2 := hA.2
    simp at hcard
    omega
  let i₁ : Fin 4 := if (0 : Fin 4) ∈ A then 0 else 1
  let i₂ : Fin 4 := if (2 : Fin 4) ∈ A then 2 else 3
  have hsub : A ⊆ {i₁, i₂} := by
    intro x hx
    fin_cases x <;> dsimp at hx ⊢
    · simp [i₁, hx]
    · simp [i₁, show (0 : Fin 4) ∉ A from fun h0 ↦ hnot01 ⟨h0, hx⟩]
    · simp [i₂, hx]
    · simp [i₂, show (2 : Fin 4) ∉ A from fun h2 ↦ hnot23 ⟨h2, hx⟩]
  have hmono := partitionMatroidInst.cost_mono rfl hsub
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h2 : (2 : Fin 4) ∈ A <;>
    simp only [i₁, i₂, h0, h2, ↓reduceIte] at hmono
  · linarith [partitionMatroidInst_cost_zero_two]
  · linarith [partitionMatroidInst_cost_zero_three]
  · linarith [partitionMatroidInst_cost_one_two]
  · linarith [partitionMatroidInst_cost_one_three]

/-- Half-integral vector on `Fin 4 × Fin 4` assigning weight `1 / 2` to red edges `(0, 0)`,
`(1, 1)`, `(2, 0)`, `(3, 2)` and blue edges `(0, 1)`, `(1, 3)`, `(2, 2)`, `(3, 3)`, and `0`
elsewhere. -/
noncomputable def partitionMatroidFracVec : AssignEdge (Fin 4) (Fin 4) → ℝ
  | Sum.inl (0, 0) => 1 / 2
  | Sum.inr (0, 1) => 1 / 2
  | Sum.inl (1, 1) => 1 / 2
  | Sum.inr (1, 3) => 1 / 2
  | Sum.inl (2, 0) => 1 / 2
  | Sum.inr (2, 2) => 1 / 2
  | Sum.inl (3, 2) => 1 / 2
  | Sum.inr (3, 3) => 1 / 2
  | _ => 0

/-- `partitionMatroidFracVec` belongs to `partitionMatroidLPPolytope`. -/
theorem partitionMatroidFracVec_mem_lpPolytope :
    partitionMatroidFracVec ∈ partitionMatroidLPPolytope := by
  rw [mem_partitionMatroidLPPolytope_iff, mem_matchingPolytope_iff]
  refine ⟨⟨fun e ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
  · rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;> simp [partitionMatroidFracVec]
  · fin_cases j <;> simp [partitionMatroidFracVec, Fin.sum_univ_four] <;> norm_num
  · fin_cases i <;> simp [partitionMatroidFracVec, Fin.sum_univ_four] <;> norm_num
  · simp [partitionGroup1, partitionMatroidFracVec, Fin.sum_univ_four]
    norm_num
  · simp [partitionGroup2, partitionMatroidFracVec, Fin.sum_univ_four]
    norm_num

/-- `partitionMatroidFracVec` achieves LP objective `114 / 5` (`22.8`). -/
theorem lpObj_partitionMatroidFracVec :
    lpObj partitionMatroidInst partitionMatroidFracVec = 114 / 5 := by
  rw [lpObj_def]
  simp [partitionMatroidInst, partitionMatroidFracVec, Fin.sum_univ_four]
  norm_num

/-- Strict integrality gap for supplier partition matroids: `partitionMatroidFracVec` is feasible in
`partitionMatroidLPPolytope` and achieves strictly smaller LP objective (`114 / 5 = 22.8`) than
every `{0, 1}`-integral feasible solution (`≥ 23`). -/
theorem partitionMatroid_no_integral_opt {z : AssignEdge (Fin 4) (Fin 4) → ℝ}
    (hz : z ∈ partitionMatroidLPPolytope) (hint : isIntegralVec z) :
    lpObj partitionMatroidInst partitionMatroidFracVec < lpObj partitionMatroidInst z := by
  obtain ⟨A, M, hA, rfl⟩ := exists_chiMatching_of_mem_partitionMatroidLPPolytope hz hint
  rw [lpObj_partitionMatroidFracVec, lpObj_chiMatching]
  have hge := (partitionMatroidInst_cost_ge_twentyThree hA).trans (partitionMatroidInst.cost_le A M)
  linarith

end PartitionMatroidCounterexample

/-! ### Integrality counterexample 3: Upgrading both suppliers and customers -/

section DualUpgradingCounterexample

/-- An instance of multiplicative assignment with simultaneous supplier and customer upgrades:
supplier upgraded/regular unit costs `0 ≤ b ≤ c`, customer upgraded/regular demands
`0 ≤ dUp ≤ dNorm`, and a combined upgrade cardinality budget `k`. -/
@[ext]
structure DualUpgradeInstance (I J : Type*) [Fintype I] [Fintype J] where
  /-- Upgraded per-unit cost `b_i` of supplier `i`. -/
  b : I → ℝ
  /-- Regular per-unit cost `c_i` of supplier `i`. -/
  c : I → ℝ
  /-- Upgraded demand `dUp_j` of customer `j`. -/
  dUp : J → ℝ
  /-- Regular demand `dNorm_j` of customer `j`. -/
  dNorm : J → ℝ
  /-- Maximum combined number `k` of upgraded suppliers and customers. -/
  k : ℕ
  /-- Upgraded supplier costs are nonnegative. -/
  b_nonneg : ∀ i, 0 ≤ b i
  /-- Upgraded supplier costs do not exceed regular supplier costs. -/
  b_le_c : ∀ i, b i ≤ c i
  /-- Upgraded customer demands are nonnegative. -/
  dUp_nonneg : ∀ j, 0 ≤ dUp j
  /-- Upgraded customer demands do not exceed regular customer demands. -/
  dUp_le_dNorm : ∀ j, dUp j ≤ dNorm j

/-- Edge index `(us, uc, i, j)` for simultaneous supplier-and-customer upgrading, where `us = true`
indicates upgrading supplier `i` and `uc = true` indicates upgrading customer `j`. -/
abbrev DualAssignEdge (I J : Type*) := Bool × Bool × I × J

/-- Unconstrained fractional perfect-matching polytope on `DualAssignEdge I J`. -/
def dualMatchingPolytope (I J : Type*) [Fintype I] [Fintype J] : Set (DualAssignEdge I J → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧
    (∀ i : I, ∑ us : Bool, ∑ uc : Bool, ∑ j : J, z (us, uc, i, j) = 1) ∧
    (∀ j : J, ∑ us : Bool, ∑ uc : Bool, ∑ i : I, z (us, uc, i, j) = 1)}

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Combined fractional upgrade weight counting `1` per upgraded supplier endpoint and `1` per
upgraded customer endpoint on each edge `(us, uc, i, j)`. -/
def dualUpgradeWeight (z : DualAssignEdge I J → ℝ) : ℝ :=
  ∑ e : DualAssignEdge I J,
    ((if e.1 then (1 : ℝ) else 0) + (if e.2.1 then (1 : ℝ) else 0)) * z e

lemma dualUpgradeWeight_def (z : DualAssignEdge I J → ℝ) :
    dualUpgradeWeight z =
      ∑ e : DualAssignEdge I J,
        ((if e.1 then (1 : ℝ) else 0) + (if e.2.1 then (1 : ℝ) else 0)) * z e := by rfl

@[simp]
lemma mem_dualMatchingPolytope_iff {z : DualAssignEdge I J → ℝ} :
    z ∈ dualMatchingPolytope I J ↔
      (∀ e, 0 ≤ z e) ∧
      (∀ i : I, ∑ us : Bool, ∑ uc : Bool, ∑ j : J, z (us, uc, i, j) = 1) ∧
      (∀ j : J, ∑ us : Bool, ∑ uc : Bool, ∑ i : I, z (us, uc, i, j) = 1) := by rfl

/-- LP relaxation polytope for simultaneous supplier-and-customer upgrades with combined budget
`inst.k`. -/
def dualLPPolytope (inst : DualUpgradeInstance I J) : Set (DualAssignEdge I J → ℝ) :=
  {z ∈ dualMatchingPolytope I J | dualUpgradeWeight z ≤ (inst.k : ℝ)}

@[simp]
lemma mem_dualLPPolytope_iff {inst : DualUpgradeInstance I J} {z : DualAssignEdge I J → ℝ} :
    z ∈ dualLPPolytope inst ↔
      z ∈ dualMatchingPolytope I J ∧ dualUpgradeWeight z ≤ (inst.k : ℝ) := by rfl

/-- LP objective function for simultaneous supplier-and-customer upgrading. -/
def dualLPObj (inst : DualUpgradeInstance I J) (z : DualAssignEdge I J → ℝ) : ℝ :=
  ∑ e : DualAssignEdge I J,
    (if e.1 then inst.b e.2.2.1 else inst.c e.2.2.1) *
    (if e.2.1 then inst.dUp e.2.2.2 else inst.dNorm e.2.2.2) * z e

lemma dualLPObj_def (inst : DualUpgradeInstance I J) (z : DualAssignEdge I J → ℝ) :
    dualLPObj inst z =
      ∑ e : DualAssignEdge I J,
        (if e.1 then inst.b e.2.2.1 else inst.c e.2.2.1) *
        (if e.2.1 then inst.dUp e.2.2.2 else inst.dNorm e.2.2.2) * z e := by rfl

/-- Integral matching objective when upgrading supplier subset `S ⊆ I`, customer subset `T ⊆ J`,
and matching `M : I ≃ J`. -/
def DualUpgradeInstance.dualMatchingObj (inst : DualUpgradeInstance I J)
    [DecidableEq I] [DecidableEq J] (S : Finset I) (T : Finset J) (M : I ≃ J) : ℝ :=
  ∑ i : I, (if i ∈ S then inst.b i else inst.c i) *
    (if M i ∈ T then inst.dUp (M i) else inst.dNorm (M i))

lemma DualUpgradeInstance.dualMatchingObj_def (inst : DualUpgradeInstance I J)
    [DecidableEq I] [DecidableEq J] (S : Finset I) (T : Finset J) (M : I ≃ J) :
    inst.dualMatchingObj S T M =
      ∑ i : I, (if i ∈ S then inst.b i else inst.c i) *
        (if M i ∈ T then inst.dUp (M i) else inst.dNorm (M i)) := by rfl

/-- Characteristic `{0, 1}`-vector on `DualAssignEdge I J` of `(S, T, M)`. -/
def dualChiMatching [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) : DualAssignEdge I J → ℝ
  | (us, uc, i, j) =>
      if j = M i ∧ us = decide (i ∈ S) ∧ uc = decide (j ∈ T) then 1 else 0

omit [Fintype I] [Fintype J] in
@[simp]
lemma dualChiMatching_apply [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) (us uc : Bool) (i : I) (j : J) :
    dualChiMatching S T M (us, uc, i, j) =
      if j = M i ∧ us = decide (i ∈ S) ∧ uc = decide (j ∈ T) then 1 else 0 := by rfl

/-- Predicate asserting that `z : DualAssignEdge I J → ℝ` is `{0, 1}`-integral. -/
def isDualIntegralVec (z : DualAssignEdge I J → ℝ) : Prop :=
  ∀ e, z e = 0 ∨ z e = 1

omit [Fintype I] [Fintype J] in
@[simp]
lemma isDualIntegralVec_iff {z : DualAssignEdge I J → ℝ} :
    isDualIntegralVec z ↔ ∀ e, z e = 0 ∨ z e = 1 := by rfl

private lemma sum_dualAssignEdge (g : DualAssignEdge I J → ℝ) :
    (∑ e : DualAssignEdge I J, g e) =
      ∑ i : I, ∑ j : J, ∑ us : Bool, ∑ uc : Bool, g (us, uc, i, j) := by
  simp only [Fintype.sum_prod_type]
  trans ∑ us : Bool, ∑ i : I, ∑ j : J, ∑ uc : Bool, g (us, uc, i, j)
  · refine Finset.sum_congr rfl fun us _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [Fintype I] in
private lemma sum_mul_dualChiMatching [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) (w : Bool → Bool → I → J → ℝ) (i : I) :
    (∑ j : J, ∑ us : Bool, ∑ uc : Bool, w us uc i j * dualChiMatching S T M (us, uc, i, j)) =
      w (decide (i ∈ S)) (decide (M i ∈ T)) i (M i) := by
  calc _ = ∑ j : J, if j = M i then
        (∑ us : Bool, ∑ uc : Bool, w us uc i (M i) *
          if us = decide (i ∈ S) ∧ uc = decide (M i ∈ T) then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = M i <;> simp [hji]
    _ = ∑ us : Bool, ∑ uc : Bool, w us uc i (M i) *
          if us = decide (i ∈ S) ∧ uc = decide (M i ∈ T) then 1 else 0 := by simp
    _ = w (decide (i ∈ S)) (decide (M i ∈ T)) i (M i) := by
        simp only [Fintype.sum_bool, mul_ite, mul_one, mul_zero]
        by_cases hiS : i ∈ S <;> by_cases hiT : M i ∈ T <;> simp [hiS, hiT]

lemma dualChiMatching_mem_dualMatchingPolytope [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) :
    dualChiMatching S T M ∈ dualMatchingPolytope I J := by
  rw [mem_dualMatchingPolytope_iff]
  refine ⟨fun e ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases e with ⟨us, uc, i, j⟩
    simp only [dualChiMatching_apply]
    split_ifs <;> norm_num
  · have hsum : ∀ us uc : Bool,
        (∑ j : J, dualChiMatching S T M (us, uc, i, j)) =
          if us = decide (i ∈ S) ∧ uc = decide (M i ∈ T) then 1 else 0 := fun us uc ↦ by
      calc _ = ∑ j : J, if j = M i then
              (if us = decide (i ∈ S) ∧ uc = decide (M i ∈ T) then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = M i <;> simp [hj]
        _ = _ := by simp
    simp_rw [hsum, Fintype.sum_bool]
    by_cases hi : i ∈ S <;> by_cases hj : M i ∈ T <;> simp [hi, hj]
  · have hsum : ∀ us uc : Bool,
        (∑ i : I, dualChiMatching S T M (us, uc, i, j)) =
          if us = decide (M.symm j ∈ S) ∧ uc = decide (j ∈ T) then 1 else 0 := fun us uc ↦ by
      rw [← Equiv.sum_comp M.symm]
      calc _ = ∑ j' : J, if j = j' then
              (if us = decide (M.symm j ∈ S) ∧ uc = decide (j ∈ T) then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            by_cases hj : j = j' <;> simp [hj]
        _ = _ := by simp
    simp_rw [hsum, Fintype.sum_bool]
    by_cases hi : M.symm j ∈ S <;> by_cases hj : j ∈ T <;> simp [hi, hj]

lemma dualUpgradeWeight_dualChiMatching [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) :
    dualUpgradeWeight (dualChiMatching S T M) = (S.card : ℝ) + (T.card : ℝ) := by
  rw [dualUpgradeWeight_def, sum_dualAssignEdge]
  simp_rw [sum_mul_dualChiMatching S T M
    (fun us uc _ _ ↦ (if us then (1 : ℝ) else 0) + (if uc then (1 : ℝ) else 0))]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Equiv.sum_comp M (fun j : J ↦ if decide (j ∈ T) = true then (1 : ℝ) else 0)]
    simp

lemma dualLPObj_dualChiMatching (inst : DualUpgradeInstance I J) [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (M : I ≃ J) :
    dualLPObj inst (dualChiMatching S T M) = inst.dualMatchingObj S T M := by
  rw [dualLPObj_def, sum_dualAssignEdge, DualUpgradeInstance.dualMatchingObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul_dualChiMatching S T M
    (fun us uc i' j' ↦ (if us then inst.b i' else inst.c i') *
      (if uc then inst.dUp j' else inst.dNorm j'))]
  by_cases hi : i ∈ S <;> by_cases hj : M i ∈ T <;> simp [hi, hj]

lemma dualUpgradeWeight_add (z₁ z₂ : DualAssignEdge I J → ℝ) :
    dualUpgradeWeight (z₁ + z₂) = dualUpgradeWeight z₁ + dualUpgradeWeight z₂ := by
  simp only [dualUpgradeWeight_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dualUpgradeWeight_smul (r : ℝ) (z : DualAssignEdge I J → ℝ) :
    dualUpgradeWeight (r • z) = r * dualUpgradeWeight z := by
  simp only [dualUpgradeWeight_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma dualLPObj_add (inst : DualUpgradeInstance I J) (z₁ z₂ : DualAssignEdge I J → ℝ) :
    dualLPObj inst (z₁ + z₂) = dualLPObj inst z₁ + dualLPObj inst z₂ := by
  simp only [dualLPObj_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dualLPObj_smul (inst : DualUpgradeInstance I J) (r : ℝ) (z : DualAssignEdge I J → ℝ) :
    dualLPObj inst (r • z) = r * dualLPObj inst z := by
  simp only [dualLPObj_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma convex_dualMatchingPolytope : Convex ℝ (dualMatchingPolytope I J) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_dualMatchingPolytope_iff] at hz₁ hz₂ ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hz₁.1 e)) (mul_nonneg hb (hz₂.1 e)),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hz₁.2.1 i, hz₂.2.1 i]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hz₁.2.2 j, hz₂.2.2 j]
    linarith

private lemma exists_unique_of_sum_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (h01 : ∀ a, g a = 0 ∨ g a = 1) (hsum : ∑ a : α, g a = 1) : ∃! a : α, g a = 1 := by
  classical
  have hnn : ∀ a : α, 0 ≤ g a := fun a ↦ by rcases h01 a with h | h <;> linarith
  have hex : ∃ a ∈ (Finset.univ : Finset α), 0 < g a := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos fun a ha ↦ hall a ha]
  obtain ⟨a₀, _, ha₀⟩ := hex
  have ha₀1 : g a₀ = 1 := by rcases h01 a₀ with h | h <;> linarith
  refine ⟨a₀, ha₀1, fun a ha ↦ ?_⟩
  by_contra hne
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) g
    (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ a₀⟩)
  have hrest : 0 ≤ ∑ x ∈ (Finset.univ.erase a).erase a₀, g x := Finset.sum_nonneg fun x _ ↦ hnn x
  linarith

/-- Every `{0, 1}`-integral point of `dualLPPolytope inst` has the form `dualChiMatching S T M`
with `S.card + T.card ≤ inst.k`. -/
theorem exists_dualChiMatching_of_mem_dualLPPolytope [DecidableEq I] [DecidableEq J]
    {inst : DualUpgradeInstance I J} {z : DualAssignEdge I J → ℝ}
    (hz : z ∈ dualLPPolytope inst) (hint : isDualIntegralVec z) :
    ∃ (S : Finset I) (T : Finset J) (M : I ≃ J),
      S.card + T.card ≤ inst.k ∧ z = dualChiMatching S T M := by
  have hmp := hz.1
  rw [mem_dualMatchingPolytope_iff] at hmp
  have hrow : ∀ i : I, ∃! p : Bool × Bool × J, z (p.1, p.2.1, i, p.2.2) = 1 := fun i ↦
    exists_unique_of_sum_eq_one (fun p ↦ hint (p.1, p.2.1, i, p.2.2))
      (by simpa only [Fintype.sum_prod_type] using hmp.2.1 i)
  have hcol : ∀ j : J, ∃! q : Bool × Bool × I, z (q.1, q.2.1, q.2.2, j) = 1 := fun j ↦
    exists_unique_of_sum_eq_one (fun q ↦ hint (q.1, q.2.1, q.2.2, j))
      (by simpa only [Fintype.sum_prod_type] using hmp.2.2 j)
  let sel : I → Bool × Bool × J := fun i ↦ Classical.choose (hrow i)
  have hsel_eq : ∀ i : I, z ((sel i).1, (sel i).2.1, i, (sel i).2.2) = 1 :=
    fun i ↦ (Classical.choose_spec (hrow i)).1
  have hsel_uniq : ∀ i : I, ∀ p : Bool × Bool × J, z (p.1, p.2.1, i, p.2.2) = 1 → p = sel i :=
    fun i p hp ↦ (Classical.choose_spec (hrow i)).2 p hp
  let f : I → J := fun i ↦ (sel i).2.2
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    obtain ⟨q₀, _, hq_uniq⟩ := hcol (f i₂)
    have h1 : ((sel i₁).1, (sel i₁).2.1, i₁) = q₀ :=
      hq_uniq _ (by dsimp; rw [← heq]; exact hsel_eq i₁)
    have h2 : ((sel i₂).1, (sel i₂).2.1, i₂) = q₀ := hq_uniq _ (hsel_eq i₂)
    exact congrArg (fun q : Bool × Bool × I ↦ q.2.2) (h1.trans h2.symm)
  have hfsurj : Function.Surjective f := fun j ↦ by
    obtain ⟨q, hq, _⟩ := hcol j
    exact ⟨q.2.2, (congrArg (fun p : Bool × Bool × J ↦ p.2.2)
      (hsel_uniq q.2.2 (q.1, q.2.1, j) hq)).symm⟩
  let M : I ≃ J := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let S : Finset I := Finset.univ.filter (fun i : I ↦ (sel i).1 = true)
  let T : Finset J := Finset.univ.filter (fun j : J ↦ (sel (M.symm j)).2.1 = true)
  have hzeq : z = dualChiMatching S T M := by
    ext ⟨us, uc, i, j⟩
    rw [dualChiMatching_apply]
    have hS : decide (i ∈ S) = (sel i).1 := by simp [S]
    have hT : decide (M i ∈ T) = (sel i).2.1 := by simp [T]
    by_cases hmatch : (us, uc, j) = sel i
    · have hj : j = M i := congrArg (fun q ↦ q.2.2) hmatch
      have hus : us = decide (i ∈ S) := (congrArg Prod.fst hmatch).trans hS.symm
      have huc : uc = decide (j ∈ T) := by rw [hj, hT]; exact congrArg (fun q ↦ q.2.1) hmatch
      have hz1 : z (us, uc, i, j) = 1 := by have h1 := hsel_eq i; rw [← hmatch] at h1; exact h1
      rw [hz1]
      simp [hj, hus, huc]
    · have hz0 : z (us, uc, i, j) = 0 :=
        (hint (us, uc, i, j)).resolve_right fun h1 ↦ hmatch (hsel_uniq i (us, uc, j) h1)
      have hcond : ¬ (j = M i ∧ us = decide (i ∈ S) ∧ uc = decide (j ∈ T)) := by
        rintro ⟨hj, hus, huc⟩
        rw [hj, hT] at huc
        rw [hS] at hus
        exact hmatch (Prod.ext hus (Prod.ext huc hj))
      simp [hz0, hcond]
  refine ⟨S, T, M, ?_, hzeq⟩
  have hwt := hz.2
  rw [hzeq, dualUpgradeWeight_dualChiMatching, ← Nat.cast_add] at hwt
  exact Nat.cast_le.mp hwt

/-- Concrete `3 × 3` simultaneous supplier-and-customer upgrade instance with `b = ![7, 2, 1]`,
`c = ![7, 5, 3]`, `dUp = ![4, 15, 8]`, `dNorm = ![9, 15, 20]`, and budget `k = 2`. -/
def dualCounterexampleInst : DualUpgradeInstance (Fin 3) (Fin 3) where
  b := ![7, 2, 1]
  c := ![7, 5, 3]
  dUp := ![4, 15, 8]
  dNorm := ![9, 15, 20]
  k := 2
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  dUp_nonneg := fun j ↦ by fin_cases j <;> norm_num
  dUp_le_dNorm := fun j ↦ by fin_cases j <;> norm_num

/-- Cyclic matching `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` on `Fin 3`. -/
def dualPerm1 : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)

/-- Characteristic vector `χ₁` upgrading `S₁ = ∅` and `T₁ = {2}` under `dualPerm1`. -/
def dualChi1 : DualAssignEdge (Fin 3) (Fin 3) → ℝ :=
  dualChiMatching ∅ ({2} : Finset (Fin 3)) dualPerm1

/-- Characteristic vector `χ₂` upgrading `S₂ = {1, 2}` and `T₂ = {0}` under `Equiv.refl (Fin 3)`. -/
def dualChi2 : DualAssignEdge (Fin 3) (Fin 3) → ℝ :=
  dualChiMatching ({1, 2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) (Equiv.refl (Fin 3))

/-- Midpoint fractional vector `(1 / 2) • χ₁ + (1 / 2) • χ₂` on `DualAssignEdge (Fin 3) (Fin 3)`. -/
noncomputable def dualFracVec : DualAssignEdge (Fin 3) (Fin 3) → ℝ :=
  (1 / 2 : ℝ) • dualChi1 + (1 / 2 : ℝ) • dualChi2

/-- `dualChi1` uses `1` upgrade and achieves objective `146`. -/
theorem dualLPObj_dualChi1 :
    dualUpgradeWeight dualChi1 = 1 ∧ dualLPObj dualCounterexampleInst dualChi1 = 146 := by
  refine ⟨by rw [dualChi1, dualUpgradeWeight_dualChiMatching]; norm_num, ?_⟩
  rw [dualChi1, dualLPObj_dualChiMatching, DualUpgradeInstance.dualMatchingObj_def,
    Fin.sum_univ_three]
  simp [dualCounterexampleInst, dualPerm1, Equiv.swap_apply_def]
  norm_num

/-- `dualChi2` uses `3` upgrades and achieves objective `78`. -/
theorem dualLPObj_dualChi2 :
    dualUpgradeWeight dualChi2 = 3 ∧ dualLPObj dualCounterexampleInst dualChi2 = 78 := by
  refine ⟨by rw [dualChi2, dualUpgradeWeight_dualChiMatching]; norm_num, ?_⟩
  rw [dualChi2, dualLPObj_dualChiMatching, DualUpgradeInstance.dualMatchingObj_def,
    Fin.sum_univ_three]
  simp [dualCounterexampleInst]
  norm_num

/-- The midpoint `dualFracVec` belongs to `dualLPPolytope dualCounterexampleInst` (`k = 2`). -/
theorem dualFracVec_mem_dualLPPolytope : dualFracVec ∈ dualLPPolytope dualCounterexampleInst := by
  rw [mem_dualLPPolytope_iff]
  refine ⟨convex_dualMatchingPolytope (dualChiMatching_mem_dualMatchingPolytope _ _ _)
    (dualChiMatching_mem_dualMatchingPolytope _ _ _) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [dualFracVec, dualUpgradeWeight_add, dualUpgradeWeight_smul, dualUpgradeWeight_smul,
    dualLPObj_dualChi1.1, dualLPObj_dualChi2.1]
  simp [dualCounterexampleInst]
  norm_num

/-- The midpoint `dualFracVec` achieves LP objective `112`. -/
theorem dualLPObj_dualFracVec : dualLPObj dualCounterexampleInst dualFracVec = 112 := by
  rw [dualFracVec, dualLPObj_add, dualLPObj_smul, dualLPObj_smul, dualLPObj_dualChi1.2,
    dualLPObj_dualChi2.2]
  norm_num

private lemma dualMatchingObj_mono (inst : DualUpgradeInstance I J)
    [DecidableEq I] [DecidableEq J] {S₁ S₂ : Finset I} {T₁ T₂ : Finset J}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) (M : I ≃ J) :
    inst.dualMatchingObj S₂ T₂ M ≤ inst.dualMatchingObj S₁ T₁ M := by
  rw [DualUpgradeInstance.dualMatchingObj_def, DualUpgradeInstance.dualMatchingObj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hs_le : (if i ∈ S₂ then inst.b i else inst.c i) ≤ (if i ∈ S₁ then inst.b i else inst.c i) :=
    if h1 : i ∈ S₁ then by simp [h1, hS h1]
    else by by_cases h2 : i ∈ S₂ <;> simp [h1, h2, inst.b_le_c i]
  have hc_le : (if M i ∈ T₂ then inst.dUp (M i) else inst.dNorm (M i)) ≤
      (if M i ∈ T₁ then inst.dUp (M i) else inst.dNorm (M i)) :=
    if h1 : M i ∈ T₁ then by simp [h1, hT h1]
    else by by_cases h2 : M i ∈ T₂ <;> simp [h1, h2, inst.dUp_le_dNorm (M i)]
  have hs_nn : 0 ≤ (if i ∈ S₂ then inst.b i else inst.c i) := by
    split_ifs
    · exact inst.b_nonneg i
    · exact (inst.b_nonneg i).trans (inst.b_le_c i)
  have hc_nn : 0 ≤ (if M i ∈ T₂ then inst.dUp (M i) else inst.dNorm (M i)) := by
    split_ifs
    · exact inst.dUp_nonneg (M i)
    · exact (inst.dUp_nonneg (M i)).trans (inst.dUp_le_dNorm (M i))
  exact mul_le_mul hs_le hc_le hc_nn (hs_nn.trans hs_le)

private lemma dualCounterexample_six_pairs_ge_113 (M : Fin 3 ≃ Fin 3) :
    113 ≤ dualCounterexampleInst.dualMatchingObj {1, 2} ∅ M ∧
    113 ≤ dualCounterexampleInst.dualMatchingObj {1} {0} M ∧
    113 ≤ dualCounterexampleInst.dualMatchingObj {1} {2} M ∧
    113 ≤ dualCounterexampleInst.dualMatchingObj {2} {0} M ∧
    113 ≤ dualCounterexampleInst.dualMatchingObj {2} {2} M ∧
    113 ≤ dualCounterexampleInst.dualMatchingObj ∅ {0, 2} M := by
  have h01 : M 0 ≠ M 1 := fun h ↦ absurd (M.injective h) (by decide)
  have h02 : M 0 ≠ M 2 := fun h ↦ absurd (M.injective h) (by decide)
  have h12 : M 1 ≠ M 2 := fun h ↦ absurd (M.injective h) (by decide)
  simp only [DualUpgradeInstance.dualMatchingObj_def, Fin.sum_univ_three]
  generalize hm0 : M 0 = m0
  generalize hm1 : M 1 = m1
  generalize hm2 : M 2 = m2
  rw [hm0] at h01 h02
  rw [hm1] at h01 h12
  rw [hm2] at h02 h12
  fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;>
    simp_all [dualCounterexampleInst] <;> norm_num

/-- Upgrading suppliers `{1, 2}` and no customers under `Equiv.refl (Fin 3)` achieves integral
objective `113`. -/
theorem dualCounterexampleInst_opt_integral_eq_113 :
    dualCounterexampleInst.dualMatchingObj ({1, 2} : Finset (Fin 3)) ∅ (Equiv.refl (Fin 3)) =
      113 := by
  rw [DualUpgradeInstance.dualMatchingObj_def, Fin.sum_univ_three]
  simp [dualCounterexampleInst]
  norm_num

/-- Every integral dual-upgrade solution `(S, T, M)` with combined upgrade count
`S.card + T.card ≤ 2` has cost at least `113`. -/
theorem dualCounterexampleInst_integral_ge_113 (S T : Finset (Fin 3)) (M : Fin 3 ≃ Fin 3)
    (hcard : S.card + T.card ≤ dualCounterexampleInst.k) :
    113 ≤ dualCounterexampleInst.dualMatchingObj S T M := by
  let S' : Finset (Fin 3) := S.erase 0
  let T' : Finset (Fin 3) := T.erase 1
  have herase_eq : dualCounterexampleInst.dualMatchingObj S' T' M =
      dualCounterexampleInst.dualMatchingObj S T M := by
    rw [DualUpgradeInstance.dualMatchingObj_def, DualUpgradeInstance.dualMatchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : (if i ∈ S' then dualCounterexampleInst.b i else dualCounterexampleInst.c i) =
        (if i ∈ S then dualCounterexampleInst.b i else dualCounterexampleInst.c i) := by
      fin_cases i <;> simp [S', dualCounterexampleInst]
    generalize hj : M i = j
    have ht :
        (if j ∈ T' then dualCounterexampleInst.dUp j else dualCounterexampleInst.dNorm j) =
        (if j ∈ T then dualCounterexampleInst.dUp j else dualCounterexampleInst.dNorm j) := by
      fin_cases j <;> simp [T', dualCounterexampleInst]
    rw [hs, ht]
  rw [← herase_eq]
  have hS'_sub : S' ⊆ {1, 2} := fun i hi ↦ by
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i <;> simp_all
  have hT'_sub : T' ⊆ {0, 2} := fun j hj ↦ by
    have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    fin_cases j <;> simp_all
  have hcard' : S'.card + T'.card ≤ 2 := by
    have h1 : S'.card ≤ S.card := Finset.card_erase_le
    have h2 : T'.card ≤ T.card := Finset.card_erase_le
    change S.card + T.card ≤ 2 at hcard
    omega
  have h6 := dualCounterexample_six_pairs_ge_113 M
  by_cases hT0 : T' = ∅
  · rw [hT0]
    exact h6.1.trans (dualMatchingObj_mono dualCounterexampleInst hS'_sub (Finset.Subset.refl ∅) M)
  · by_cases hS0 : S' = ∅
    · rw [hS0]
      exact h6.2.2.2.2.2.trans
        (dualMatchingObj_mono dualCounterexampleInst (Finset.Subset.refl ∅) hT'_sub M)
    · have hSc1 : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
      have hTc1 : 1 ≤ T'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (by omega : S'.card = 1)
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by omega : T'.card = 1)
      have hs_mem : s ∈ ({1, 2} : Finset (Fin 3)) :=
        hS'_sub (hs ▸ Finset.mem_singleton_self s)
      have ht_mem : t ∈ ({0, 2} : Finset (Fin 3)) :=
        hT'_sub (ht ▸ Finset.mem_singleton_self t)
      rw [hs, ht]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem ht_mem
      rcases hs_mem with rfl | rfl <;> rcases ht_mem with rfl | rfl
      · exact h6.2.1
      · exact h6.2.2.1
      · exact h6.2.2.2.1
      · exact h6.2.2.2.2.1

/-- Strict integrality gap for simultaneous supplier-and-customer upgrading: `dualFracVec` is
feasible in `dualLPPolytope dualCounterexampleInst` and achieves strictly smaller LP objective
(`112`) than every `{0, 1}`-integral feasible solution (`≥ 113`). -/
theorem dualUpgrading_no_integral_opt {z : DualAssignEdge (Fin 3) (Fin 3) → ℝ}
    (hz : z ∈ dualLPPolytope dualCounterexampleInst) (hint : isDualIntegralVec z) :
    dualLPObj dualCounterexampleInst dualFracVec < dualLPObj dualCounterexampleInst z := by
  obtain ⟨S, T, M, hcard, rfl⟩ := exists_dualChiMatching_of_mem_dualLPPolytope hz hint
  rw [dualLPObj_dualFracVec, dualLPObj_dualChiMatching]
  linarith [dualCounterexampleInst_integral_ge_113 S T M hcard]

end DualUpgradingCounterexample

end Papers.arxiv_2504_07663
