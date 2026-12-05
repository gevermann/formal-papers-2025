module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.ChanceConstrained.Partition
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CC-PMSP Formulations, Sequence Equivalence, and IP Subproblem/DetEq Analyses

Formalization of the Chance-Constrained Parallel Machine Scheduling Problem (CC-PMSP), its
single-commodity flow (SCF) and Miller-Tucker-Zemlin (MTZ) scheduling subproblems, their
equivalence with duplicate-free job sequences via `Scheduling.IsImmediateFlow`, and the
decomposition master/subproblem and deterministic equivalent models.

## Main declarations

- **Problem parameters & sequence timing**: `MachineSchedulingProblem`, `seqTailTime`,
  `seqPrefixTime`, `seqTime`, `seqTime_nil`, `seqTime_singleton`, `seqTime_cons_cons`,
  `seqPrefixTime_concat_ne_nil`, `seqTime_concat_ne_nil`.
- **Generic CCP, CC-PMSP & Master**: `IsGenericMeasureCCPFeasible`, `ccObjective`,
  `IsMasterDetFeasible`, `IsSubproblemY`, `IsSCFSubproblem`, `IsMTZSubproblem`,
  `IsMachineSCFScheduleFeasible`, `IsMachineMTZScheduleFeasible`, `IsMachineSeqFeasible`,
  `IsMeasureCCPFeasible`, `IsWeightedCCPFeasible`, `IsMasterPairFeasible`.
- **Flow-to-sequence equivalence**: `optFlowToImmediate`, `immediateFlowToOpt`,
  `isSubproblemY_iff_isImmediateFlow`, `isMachineSCFScheduleFeasible_iff_seq`,
  `isMachineMTZScheduleFeasible_iff_seq`, `isMachineSCFScheduleFeasible_iff_mtz`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex` (`\label{FO:1}`–`\label{Binary:1}`).
- `sections-appendix.tex`.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in `\label{SubProblemIP}` and
`\label{Deterministic}`.
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff)
open Scheduling (sourceNode sinkNode IsImmediateFlow isImmediateFlow_iff IsChainArc chainNodes
  xOfChain yOfChain isImmediateFlow_chainToFlow isChainArc_nil_iff
  isChainArc_sourceNode_cons_iff isChainArc_sinkNode_iff_of_ne_nil isChainArc_inr_inr_iff_getElem)

/-! ### 1. CC-PMSP Parameters and Sequence Timing -/

/-- Parameter data for an instance of the Chance-Constrained Parallel Machine Scheduling Problem
(CC-PMSP) with job type `J`, machine type `M`, and scenario type `Ω`. Dummy node `0` is modeled by
`none : Option J` and job `j : J` by `some j`. -/
@[ext]
structure MachineSchedulingProblem (J M Ω : Type*) where
  /-- Utility `f_j` earned when job `j` is assigned to a machine. -/
  utility : J → ℝ
  /-- Processing/execution time `t_j^ω` of job `j` in scenario `ω`. -/
  execTime : Ω → J → ℝ
  /-- Setup time `d_{jk}^ω` from job `j` to `k ∈ J ∪ {0}` in scenario `ω`. -/
  setupTime : Ω → J → Option J → ℝ
  /-- Machine time availability threshold `T`. -/
  avail : ℝ
  /-- Maximum number of jobs `B` assignable to a single machine. -/
  capB : ℕ
  /-- Risk tolerance `ε ∈ (0, 1)`. -/
  risk : ℝ
  /-- Scenario probability weights `p^ω`. -/
  prob : Ω → ℝ
  /-- Big-`M` upper bound parameter. -/
  bigM : ℝ

section SequenceTiming
variable {J : Type*}

/-- Accumulated setup plus execution tail time after a preceding job `prev : J`. -/
def seqTailTime (exec : J → ℝ) (setup : J → Option J → ℝ) : J → List J → ℝ
  | _, [] => 0
  | prev, k :: ks => setup prev (some k) + exec k + seqTailTime exec setup k ks

lemma seqTailTime_def (exec : J → ℝ) (setup : J → Option J → ℝ) (prev : J) (ks : List J) :
    seqTailTime exec setup prev ks = match ks with
      | [] => 0
      | k :: ks' => setup prev (some k) + exec k + seqTailTime exec setup k ks' := by
  cases ks <;> rfl

@[simp, grind =]
theorem seqTailTime_nil (exec : J → ℝ) (setup : J → Option J → ℝ) (prev : J) :
    seqTailTime exec setup prev [] = 0 := rfl

@[simp, grind =]
theorem seqTailTime_cons (exec : J → ℝ) (setup : J → Option J → ℝ) (prev k : J) (ks : List J) :
    seqTailTime exec setup prev (k :: ks) =
      setup prev (some k) + exec k + seqTailTime exec setup k ks := rfl

/-- Prefix scheduling time of job list `L` (execution times and intermediate setups, omitting the
final return-to-dummy setup `d_{last, 0}`). -/
def seqPrefixTime (exec : J → ℝ) (setup : J → Option J → ℝ) : List J → ℝ
  | [] => 0
  | j :: js => exec j + seqTailTime exec setup j js

lemma seqPrefixTime_def (exec : J → ℝ) (setup : J → Option J → ℝ) (L : List J) :
    seqPrefixTime exec setup L = match L with
      | [] => 0
      | j :: js => exec j + seqTailTime exec setup j js := by
  cases L <;> rfl

@[simp, grind =]
theorem seqPrefixTime_nil (exec : J → ℝ) (setup : J → Option J → ℝ) :
    seqPrefixTime exec setup [] = 0 := rfl

@[simp, grind =]
theorem seqPrefixTime_singleton (exec : J → ℝ) (setup : J → Option J → ℝ) (j : J) :
    seqPrefixTime exec setup [j] = exec j := by
  simp [seqPrefixTime_def]

@[simp, grind =]
theorem seqPrefixTime_cons_cons (exec : J → ℝ) (setup : J → Option J → ℝ) (j k : J)
    (js : List J) :
    seqPrefixTime exec setup (j :: k :: js) =
      exec j + setup j (some k) + seqPrefixTime exec setup (k :: js) := by
  simp only [seqPrefixTime_def, seqTailTime_cons]; ring

theorem seqTailTime_concat (exec : J → ℝ) (setup : J → Option J → ℝ) (prev : J) (xs : List J)
    (last : J) :
    seqTailTime exec setup prev (xs ++ [last]) =
      seqTailTime exec setup prev xs +
        setup ((prev :: xs).getLast (List.cons_ne_nil prev xs)) (some last) + exec last := by
  induction xs generalizing prev with
  | nil => simp [seqTailTime_def]
  | cons x xs ih =>
    simp only [List.cons_append, seqTailTime_cons, ih x]
    have hlast : (prev :: x :: xs).getLast (List.cons_ne_nil prev (x :: xs)) =
        (x :: xs).getLast (List.cons_ne_nil x xs) := List.getLast_cons (List.cons_ne_nil x xs)
    rw [hlast]; ring

theorem seqPrefixTime_concat_ne_nil (exec : J → ℝ) (setup : J → Option J → ℝ) {xs : List J}
    (hxs : xs ≠ []) (last : J) :
    seqPrefixTime exec setup (xs ++ [last]) =
      seqPrefixTime exec setup xs + setup (xs.getLast hxs) (some last) + exec last := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons x xs =>
    simp only [List.cons_append, seqPrefixTime, seqTailTime_concat]; ring

/-- Total machine scheduling time of job list `L`, including all execution times, consecutive
job-to-job setup times, and the final return-to-dummy setup `d_{last, 0}` (`0` when `L = []`). -/
def seqTime (exec : J → ℝ) (setup : J → Option J → ℝ) : List J → ℝ
  | [] => 0
  | j :: js =>
    seqPrefixTime exec setup (j :: js) + setup ((j :: js).getLast (List.cons_ne_nil j js)) none

lemma seqTime_def (exec : J → ℝ) (setup : J → Option J → ℝ) (L : List J) :
    seqTime exec setup L = match L with
      | [] => 0
      | j :: js =>
        seqPrefixTime exec setup (j :: js) +
          setup ((j :: js).getLast (List.cons_ne_nil j js)) none := by
  cases L <;> rfl

@[simp, grind =]
theorem seqTime_nil (exec : J → ℝ) (setup : J → Option J → ℝ) :
    seqTime exec setup [] = 0 := rfl

@[simp, grind =]
theorem seqTime_singleton (exec : J → ℝ) (setup : J → Option J → ℝ) (j : J) :
    seqTime exec setup [j] = exec j + setup j none := by
  simp [seqTime_def]

@[simp, grind =]
theorem seqTime_cons_cons (exec : J → ℝ) (setup : J → Option J → ℝ) (j k : J) (js : List J) :
    seqTime exec setup (j :: k :: js) =
      exec j + setup j (some k) + seqTime exec setup (k :: js) := by
  simp only [seqTime_def, seqPrefixTime_cons_cons, List.getLast_cons (List.cons_ne_nil k js)]
  ring

theorem seqTime_eq_prefix_add_setup {exec : J → ℝ} {setup : J → Option J → ℝ} {L : List J}
    (hL : L ≠ []) :
    seqTime exec setup L = seqPrefixTime exec setup L + setup (L.getLast hL) none := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons j js => rfl

theorem seqTime_concat_ne_nil (exec : J → ℝ) (setup : J → Option J → ℝ) {xs : List J}
    (hxs : xs ≠ []) (last : J) :
    seqTime exec setup (xs ++ [last]) =
      seqPrefixTime exec setup xs + setup (xs.getLast hxs) (some last) +
        exec last + setup last none := by
  have hne : xs ++ [last] ≠ [] := by simp
  rw [seqTime_eq_prefix_add_setup hne, seqPrefixTime_concat_ne_nil exec setup hxs last,
    List.getLast_concat]

theorem seqPrefixTime_nonneg {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) (L : List J) :
    0 ≤ seqPrefixTime exec setup L := by
  induction L with
  | nil => simp
  | cons j js ih =>
    cases js with
    | nil => simpa using hexec j
    | cons k ks =>
      rw [seqPrefixTime_cons_cons]
      exact add_nonneg (add_nonneg (hexec j) (hsetup j (some k))) ih

theorem seqTime_nonneg {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) (L : List J) :
    0 ≤ seqTime exec setup L := by
  cases L with
  | nil => simp
  | cons j js =>
    rw [seqTime_eq_prefix_add_setup (List.cons_ne_nil j js)]
    exact add_nonneg (seqPrefixTime_nonneg hexec hsetup (j :: js)) (hsetup _ none)

end SequenceTiming

/-! ### 2. Generic CCP, CC-PMSP, Master, and Subproblem Formulations -/

section Formulations
variable {J M Ω : Type*}

/-- Generic chance-constrained binary linear program `(1a)-(1d)` cast via
`ChanceConstrained.IsMeasureJCCFeasible`. -/
def IsGenericMeasureCCPFeasible {X Ξ : Type*} [MeasurableSpace Ξ] [Fintype X]
    {mCon qJcc : ℕ} (P : MeasureTheory.Measure Ξ) (A : Fin mCon → X → ℝ) (b : Fin mCon → ℝ)
    (gJcc : Fin qJcc → (X → ℝ) → Ξ → ℝ) (ε : ℝ) (x : X → ℝ) : Prop :=
  (∀ i : X, IsBinary (x i)) ∧
  (∀ r : Fin mCon, ∑ i : X, A r i * x i ≤ b r) ∧
  ChanceConstrained.IsMeasureJCCFeasible P gJcc ε x

lemma isGenericMeasureCCPFeasible_def {X Ξ : Type*} [MeasurableSpace Ξ] [Fintype X]
    {mCon qJcc : ℕ} (P : MeasureTheory.Measure Ξ) (A : Fin mCon → X → ℝ) (b : Fin mCon → ℝ)
    (gJcc : Fin qJcc → (X → ℝ) → Ξ → ℝ) (ε : ℝ) (x : X → ℝ) :
    IsGenericMeasureCCPFeasible P A b gJcc ε x =
      ((∀ i : X, IsBinary (x i)) ∧
        (∀ r : Fin mCon, ∑ i : X, A r i * x i ≤ b r) ∧
        ChanceConstrained.IsMeasureJCCFeasible P gJcc ε x) := rfl

@[simp, grind =]
theorem isGenericMeasureCCPFeasible_iff {X Ξ : Type*} [MeasurableSpace Ξ] [Fintype X]
    {mCon qJcc : ℕ} {P : MeasureTheory.Measure Ξ} {A : Fin mCon → X → ℝ} {b : Fin mCon → ℝ}
    {gJcc : Fin qJcc → (X → ℝ) → Ξ → ℝ} {ε : ℝ} {x : X → ℝ} :
    IsGenericMeasureCCPFeasible P A b gJcc ε x ↔
      (∀ i : X, IsBinary (x i)) ∧
        (∀ r : Fin mCon, ∑ i : X, A r i * x i ≤ b r) ∧
        ChanceConstrained.IsMeasureJCCFeasible P gJcc ε x := Iff.rfl

/-- Subproblem routing constraints `(3a)-(3e),(3g)` defining `Y(x, ω)` on machine `m`:
degree constraints for jobs and dummy node `none`, no self-loops on jobs, and binary `y`. -/
def IsSubproblemY [Fintype J] (x : J → M → ℝ) (y : Option J → Option J → ℝ) (m : M) : Prop :=
  (∀ u v : Option J, IsBinary (y u v)) ∧
  (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
  (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
  (∑ k : Option J, y none k = 1) ∧
  (∑ j : Option J, y j none = 1) ∧
  (∀ j : J, y (some j) (some j) = 0)

lemma isSubproblemY_def [Fintype J] (x : J → M → ℝ) (y : Option J → Option J → ℝ) (m : M) :
    IsSubproblemY x y m =
      ((∀ u v : Option J, IsBinary (y u v)) ∧
        (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
        (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
        (∑ k : Option J, y none k = 1) ∧
        (∑ j : Option J, y j none = 1) ∧
        (∀ j : J, y (some j) (some j) = 0)) := rfl

@[simp, grind =]
theorem isSubproblemY_iff [Fintype J] {x : J → M → ℝ} {y : Option J → Option J → ℝ} {m : M} :
    IsSubproblemY x y m ↔
      (∀ u v : Option J, IsBinary (y u v)) ∧
        (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
        (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
        (∑ k : Option J, y none k = 1) ∧
        (∑ j : Option J, y j none = 1) ∧
        (∀ j : J, y (some j) (some j) = 0) := Iff.rfl

namespace MachineSchedulingProblem

/-- CC-PMSP objective function `∑_{j ∈ J} ∑_{m ∈ M} f_j x_{jm}`. -/
def ccObjective [Fintype J] [Fintype M] (P : MachineSchedulingProblem J M Ω)
    (x : J → M → ℝ) : ℝ :=
  ∑ j : J, ∑ m : M, P.utility j * x j m

lemma ccObjective_def [Fintype J] [Fintype M] (P : MachineSchedulingProblem J M Ω)
    (x : J → M → ℝ) :
    P.ccObjective x = ∑ j : J, ∑ m : M, P.utility j * x j m := rfl

@[simp, grind =]
theorem ccObjective_apply [Fintype J] [Fintype M] (P : MachineSchedulingProblem J M Ω)
    (x : J → M → ℝ) :
    P.ccObjective x = ∑ j : J, ∑ m : M, P.utility j * x j m := rfl

/-- Deterministic master assignment constraints `(2b)-(2c),(2e)` / `(6b)-(6c),(6e)`:
binary `x_{jm}`, at most one machine per job, and at most `B` jobs per machine. -/
def IsMasterDetFeasible [Fintype J] [Fintype M] (P : MachineSchedulingProblem J M Ω)
    (x : J → M → ℝ) : Prop :=
  (∀ j m, IsBinary (x j m)) ∧
  (∀ j : J, ∑ m : M, x j m ≤ 1) ∧
  (∀ m : M, ∑ j : J, x j m ≤ (P.capB : ℝ))

lemma isMasterDetFeasible_def [Fintype J] [Fintype M] (P : MachineSchedulingProblem J M Ω)
    (x : J → M → ℝ) :
    P.IsMasterDetFeasible x =
      ((∀ j m, IsBinary (x j m)) ∧
        (∀ j : J, ∑ m : M, x j m ≤ 1) ∧
        (∀ m : M, ∑ j : J, x j m ≤ (P.capB : ℝ))) := rfl

@[simp, grind =]
theorem isMasterDetFeasible_iff [Fintype J] [Fintype M] {P : MachineSchedulingProblem J M Ω}
    {x : J → M → ℝ} :
    P.IsMasterDetFeasible x ↔
      (∀ j m, IsBinary (x j m)) ∧
        (∀ j : J, ∑ m : M, x j m ≤ 1) ∧
        (∀ m : M, ∑ j : J, x j m ≤ (P.capB : ℝ)) := Iff.rfl

/-- Single-Commodity Flow (SCF) constraints `(4a)-(4c)` defining `S_m^{SCF}(y, ω)`. -/
def IsSCFSubproblem [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (y u : Option J → Option J → ℝ) : Prop :=
  (∀ j : J,
    (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
      ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
  (∀ a b : Option J, u a b ≤ P.avail * y a b) ∧
  (∀ a b : Option J, 0 ≤ u a b)

lemma isSCFSubproblem_def [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (y u : Option J → Option J → ℝ) :
    P.IsSCFSubproblem ω y u =
      ((∀ j : J,
        (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
          ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, u a b ≤ P.avail * y a b) ∧
        (∀ a b : Option J, 0 ≤ u a b)) := rfl

@[simp, grind =]
theorem isSCFSubproblem_iff [Fintype J] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {y u : Option J → Option J → ℝ} :
    P.IsSCFSubproblem ω y u ↔
      (∀ j : J,
        (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
          ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, u a b ≤ P.avail * y a b) ∧
        (∀ a b : Option J, 0 ≤ u a b) := Iff.rfl

/-- Miller-Tucker-Zemlin (MTZ) subtour-elimination and time-limit constraints `S_m^{MTZ}(y, ω)`
(`sections-appendix.tex`). -/
def IsMTZSubproblem (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (y : Option J → Option J → ℝ) (v : Option J → ℝ) : Prop :=
  (∀ (j : J) (k : Option J),
    v (some j) - v k + P.execTime ω j + P.setupTime ω j k ≤ P.bigM * (1 - y (some j) k)) ∧
  (∀ a : Option J, 0 ≤ v a ∧ v a ≤ P.avail)

lemma isMTZSubproblem_def (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (y : Option J → Option J → ℝ) (v : Option J → ℝ) :
    P.IsMTZSubproblem ω y v =
      ((∀ (j : J) (k : Option J),
        v (some j) - v k + P.execTime ω j + P.setupTime ω j k ≤ P.bigM * (1 - y (some j) k)) ∧
        (∀ a : Option J, 0 ≤ v a ∧ v a ≤ P.avail)) := rfl

@[simp, grind =]
theorem isMTZSubproblem_iff {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {y : Option J → Option J → ℝ} {v : Option J → ℝ} :
    P.IsMTZSubproblem ω y v ↔
      (∀ (j : J) (k : Option J),
        v (some j) - v k + P.execTime ω j + P.setupTime ω j k ≤ P.bigM * (1 - y (some j) k)) ∧
        (∀ a : Option J, 0 ≤ v a ∧ v a ≤ P.avail) := Iff.rfl

/-- Machine `(m, ω)` SCF subproblem feasibility: `∃ y ∈ Y(x, ω)_m, ∃ u ∈ S_m^{SCF}(y, ω)`. -/
def IsMachineSCFScheduleFeasible [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) : Prop :=
  ∃ y u : Option J → Option J → ℝ, IsSubproblemY x y m ∧ P.IsSCFSubproblem ω y u

lemma isMachineSCFScheduleFeasible_def [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) :
    P.IsMachineSCFScheduleFeasible ω x m =
      (∃ y u : Option J → Option J → ℝ, IsSubproblemY x y m ∧ P.IsSCFSubproblem ω y u) := rfl

@[simp, grind =]
theorem isMachineSCFScheduleFeasible_iff [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} :
    P.IsMachineSCFScheduleFeasible ω x m ↔
      ∃ y u : Option J → Option J → ℝ, IsSubproblemY x y m ∧ P.IsSCFSubproblem ω y u := Iff.rfl

/-- Machine `(m, ω)` MTZ subproblem feasibility: `∃ y ∈ Y(x, ω)_m, ∃ v ∈ S_m^{MTZ}(y, ω)`. -/
def IsMachineMTZScheduleFeasible [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) : Prop :=
  ∃ (y : Option J → Option J → ℝ) (v : Option J → ℝ),
    IsSubproblemY x y m ∧ P.IsMTZSubproblem ω y v

lemma isMachineMTZScheduleFeasible_def [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) :
    P.IsMachineMTZScheduleFeasible ω x m =
      (∃ (y : Option J → Option J → ℝ) (v : Option J → ℝ),
        IsSubproblemY x y m ∧ P.IsMTZSubproblem ω y v) := rfl

@[simp, grind =]
theorem isMachineMTZScheduleFeasible_iff [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} :
    P.IsMachineMTZScheduleFeasible ω x m ↔
      ∃ (y : Option J → Option J → ℝ) (v : Option J → ℝ),
        IsSubproblemY x y m ∧ P.IsMTZSubproblem ω y v := Iff.rfl

/-- Explicit sequence-level subproblem feasibility on `(m, ω)`: there exists a duplicate-free list
`L` containing exactly `{j | x j m = 1}` with total time `seqTime ≤ P.avail`. -/
def IsMachineSeqFeasible (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) : Prop :=
  ∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ x j m = 1) ∧
    seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail

lemma isMachineSeqFeasible_def (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) :
    P.IsMachineSeqFeasible ω x m =
      (∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ x j m = 1) ∧
        seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail) := rfl

@[simp, grind =]
theorem isMachineSeqFeasible_iff {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {x : J → M → ℝ} {m : M} :
    P.IsMachineSeqFeasible ω x m ↔
      ∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ x j m = 1) ∧
        seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail := Iff.rfl

/-- Scenario feasibility set in `ω` for all machines simultaneously. -/
def scfScenarioSet [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω) :
    Set (J → M → ℝ) :=
  {x | ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m}

lemma scfScenarioSet_def [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω) :
    P.scfScenarioSet ω = {x | ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m} := rfl

@[simp, grind =]
theorem mem_scfScenarioSet_iff [Fintype J] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {x : J → M → ℝ} :
    x ∈ P.scfScenarioSet ω ↔ ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m := Iff.rfl

/-- Measure-theoretic CC-PMSP feasibility `(2a)-(2e)` expressed directly via
`ChanceConstrained.IsMeasureJCCFeasible` with a `Fin 1` indicator for `x ∈ scfScenarioSet`. -/
noncomputable def IsMeasureCCPFeasible [Fintype J] [Fintype M] [MeasurableSpace Ω]
    (P : MachineSchedulingProblem J M Ω) (μ : MeasureTheory.Measure Ω) (x : J → M → ℝ) : Prop :=
  P.IsMasterDetFeasible x ∧
  ChanceConstrained.IsMeasureJCCFeasible μ
    (fun (_ : Fin 1) (x' : J → M → ℝ) (ω : Ω) ↦
      by classical exact if x' ∈ P.scfScenarioSet ω then (0 : ℝ) else 1)
    P.risk x

lemma isMeasureCCPFeasible_def [Fintype J] [Fintype M] [MeasurableSpace Ω]
    (P : MachineSchedulingProblem J M Ω) (μ : MeasureTheory.Measure Ω) (x : J → M → ℝ) :
    P.IsMeasureCCPFeasible μ x =
      (P.IsMasterDetFeasible x ∧
        ChanceConstrained.IsMeasureJCCFeasible μ
          (fun (_ : Fin 1) (x' : J → M → ℝ) (ω : Ω) ↦
            by classical exact if x' ∈ P.scfScenarioSet ω then (0 : ℝ) else 1)
          P.risk x) := rfl

@[simp, grind =]
theorem isMeasureCCPFeasible_iff [Fintype J] [Fintype M] [MeasurableSpace Ω]
    {P : MachineSchedulingProblem J M Ω} {μ : MeasureTheory.Measure Ω} {x : J → M → ℝ} :
    P.IsMeasureCCPFeasible μ x ↔
      P.IsMasterDetFeasible x ∧
        1 - P.risk ≤ μ.real {ω | ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m} := by
  simp only [isMeasureCCPFeasible_def, ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have hev : {ξ | ((by classical exact if x ∈ P.scfScenarioSet ξ then (0 : ℝ) else 1) : ℝ) ≤ 0} =
      {ω | ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    split_ifs with h
    · exact iff_of_true le_rfl (mem_scfScenarioSet_iff.mp h)
    · exact iff_of_false (by norm_num) (fun hm ↦ h (mem_scfScenarioSet_iff.mpr hm))
  rw [hev]

/-- Weighted finite-scenario CC-PMSP feasibility `(5)` via
`ChanceConstrained.IsWeightedJCCFeasible`. -/
def IsWeightedCCPFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) : Prop :=
  ChanceConstrained.IsWeightedJCCFeasible {x' | P.IsMasterDetFeasible x'}
    P.scfScenarioSet P.prob P.risk x

lemma isWeightedCCPFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) :
    P.IsWeightedCCPFeasible x =
      ChanceConstrained.IsWeightedJCCFeasible {x' | P.IsMasterDetFeasible x'}
        P.scfScenarioSet P.prob P.risk x := rfl

@[simp, grind =]
theorem isWeightedCCPFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      P.IsMasterDetFeasible x ∧
        1 - P.risk ≤
          ∑ ω ∈ ChanceConstrained.feasibleScenarios P.scfScenarioSet x, P.prob ω :=
  ChanceConstrained.isWeightedJCCFeasible_iff

/-- Decomposition Master feasible pair `(x, z)` for `(MasterProblem)` `(6a)-(6f)` without added
cuts: deterministic master constraints, binary `z^ω`, and `∑ p^ω z^ω ≥ 1 - ε`. -/
def IsMasterPairFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) : Prop :=
  P.IsMasterDetFeasible x ∧
  (∀ ω : Ω, IsBinary (z ω)) ∧
  1 - P.risk ≤ ∑ ω : Ω, P.prob ω * z ω

lemma isMasterPairFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    P.IsMasterPairFeasible x z =
      (P.IsMasterDetFeasible x ∧
        (∀ ω : Ω, IsBinary (z ω)) ∧
        1 - P.risk ≤ ∑ ω : Ω, P.prob ω * z ω) := rfl

@[simp, grind =]
theorem isMasterPairFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ} :
    P.IsMasterPairFeasible x z ↔
      P.IsMasterDetFeasible x ∧
        (∀ ω : Ω, IsBinary (z ω)) ∧
        1 - P.risk ≤ ∑ ω : Ω, P.prob ω * z ω := Iff.rfl

/-- Exact correspondence between weighted finite-scenario CC-PMSP feasibility `(5)` and the
existence of a binary scenario indicator `z` satisfying `(MasterProblem)` `(6)` and scheduling
feasibility whenever `z^ω = 1`. -/
theorem isWeightedCCPFeasible_iff_exists_masterPair [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω) {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      ∃ z : Ω → ℝ, P.IsMasterPairFeasible x z ∧
        (∀ ω : Ω, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m) := by
  rw [isWeightedCCPFeasible_def,
    ChanceConstrained.isWeightedJCCFeasible_iff_exists_binary_relaxed hp]
  constructor
  · rintro ⟨hx, z, hzbin, hzfeas, hsum⟩
    refine ⟨z, ⟨hx, hzbin, hsum⟩, fun ω hω m ↦ ?_⟩
    exact (mem_scfScenarioSet_iff.mp (hzfeas ω hω)) m
  · rintro ⟨z, ⟨hx, hzbin, hsum⟩, hzfeas⟩
    exact ⟨hx, z, hzbin, fun ω hω ↦ mem_scfScenarioSet_iff.mpr (hzfeas ω hω), hsum⟩

/-- Under uniform scenario weights `p^ω = 1 / |Ω|` on nonempty `Fin n` with `0 ≤ ε`, weighted
finite-scenario CC-PMSP feasibility coincides with empirical sample JCC feasibility
(`ChanceConstrained.IsSampleJCCFeasible`). -/
theorem isWeightedCCPFeasible_uniform_iff_sampleJCC [Fintype J] [Fintype M] {n : ℕ}
    (hn : 0 < n) {P : MachineSchedulingProblem J M (Fin n)} (hrisk : 0 ≤ P.risk)
    (hprob : P.prob = ChanceConstrained.uniformScenarioWeight (Fin n)) {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      P.IsMasterDetFeasible x ∧
        ChanceConstrained.IsSampleJCCFeasible
          (fun (_ : Fin 1) (x' : J → M → ℝ) (ω : Fin n) ↦
            by classical exact if x' ∈ P.scfScenarioSet ω then (0 : ℝ) else 1)
          id P.risk x := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [isWeightedCCPFeasible_def, hprob, ChanceConstrained.isWeightedJCCFeasible_uniform_iff hrisk]
  simp only [ChanceConstrained.isSampleJCCFeasible_fin_one_iff, Set.mem_ofPred_eq, id_eq]
  have hsum : (∑ ω : Fin n,
      if ((by classical exact if x ∈ P.scfScenarioSet ω then (0 : ℝ) else 1) : ℝ) ≤ 0
      then (1 : ℝ) else 0) =
      ((ChanceConstrained.feasibleScenarios P.scfScenarioSet x).card : ℝ) := by
    classical
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun ω : Fin n ↦
        (if x ∈ P.scfScenarioSet ω then (0 : ℝ) else 1) ≤ 0) =
        ChanceConstrained.feasibleScenarios P.scfScenarioSet x := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ChanceConstrained.mem_feasibleScenarios_iff]
      split_ifs with h <;> simp [h]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : (ChanceConstrained.feasibleScenarios P.scfScenarioSet x).card +
      (ChanceConstrained.infeasibleScenarios P.scfScenarioSet x).card = n := by
    simpa [Fintype.card_fin] using
      ChanceConstrained.card_feasibleScenarios_add_card_infeasibleScenarios P.scfScenarioSet x
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle_iff : (ChanceConstrained.infeasibleScenarios P.scfScenarioSet x).card ≤
      ⌊P.risk * (n : ℝ)⌋₊ ↔
      1 - P.risk ≤ (n : ℝ)⁻¹ *
        ((ChanceConstrained.feasibleScenarios P.scfScenarioSet x).card : ℝ) := by
    rw [Nat.le_floor_iff (mul_nonneg hrisk hn'.le), ← div_le_iff₀ hn']
    have hcast : ((ChanceConstrained.feasibleScenarios P.scfScenarioSet x).card : ℝ) +
        ((ChanceConstrained.infeasibleScenarios P.scfScenarioSet x).card : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard
    have hdiv : ((ChanceConstrained.infeasibleScenarios P.scfScenarioSet x).card : ℝ) / n =
        1 - (n : ℝ)⁻¹ * ((ChanceConstrained.feasibleScenarios P.scfScenarioSet x).card : ℝ) := by
      field_simp [hn'.ne']; linarith
    rw [hdiv]
    constructor <;> intro h <;> linarith
  simp only [Fintype.card_fin, hle_iff]

end MachineSchedulingProblem

end Formulations

/-! ### 3. Flow-to-Sequence Equivalence for SCF and MTZ Subproblems -/

section SubproblemEquivalence
variable {J M Ω : Type*}

/-- Embed a routing flow `y : Option J → Option J → ℝ` (with single dummy node `none`) into
`Scheduling.IsImmediateFlow` on `Bool ⊕ J` (`sourceNode = Sum.inl false`,
`sinkNode = Sum.inl true`). -/
def optFlowToImmediate (y : Option J → Option J → ℝ) : (Bool ⊕ J) → (Bool ⊕ J) → ℝ
  | Sum.inl false, Sum.inl false => 0
  | Sum.inl false, Sum.inl true => y none none
  | Sum.inl false, Sum.inr k => y none (some k)
  | Sum.inl true, _ => 0
  | Sum.inr _, Sum.inl false => 0
  | Sum.inr j, Sum.inl true => y (some j) none
  | Sum.inr j, Sum.inr k => y (some j) (some k)

/-- Inverse projection from a `Bool ⊕ J` flow back to `Option J → Option J → ℝ`. -/
def immediateFlowToOpt (y' : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) : Option J → Option J → ℝ
  | none, none => y' sourceNode sinkNode
  | none, some k => y' sourceNode (Sum.inr k)
  | some j, none => y' (Sum.inr j) sinkNode
  | some j, some k => y' (Sum.inr j) (Sum.inr k)

@[simp]
theorem immediateFlowToOpt_optFlowToImmediate (y : Option J → Option J → ℝ) :
    immediateFlowToOpt (optFlowToImmediate y) = y := by
  funext u v
  rcases u with _ | j <;> rcases v with _ | k <;> rfl

@[simp]
theorem optFlowToImmediate_source_sink (y : Option J → Option J → ℝ) :
    optFlowToImmediate y sourceNode sinkNode = y none none := rfl

@[simp]
theorem optFlowToImmediate_source_inr (y : Option J → Option J → ℝ) (k : J) :
    optFlowToImmediate y sourceNode (Sum.inr k) = y none (some k) := rfl

@[simp]
theorem optFlowToImmediate_inr_sink (y : Option J → Option J → ℝ) (j : J) :
    optFlowToImmediate y (Sum.inr j) sinkNode = y (some j) none := rfl

@[simp]
theorem optFlowToImmediate_inr_inr (y : Option J → Option J → ℝ) (j k : J) :
    optFlowToImmediate y (Sum.inr j) (Sum.inr k) = y (some j) (some k) := rfl

theorem optFlowToImmediate_isBinary {y : Option J → Option J → ℝ}
    (hy : ∀ u v : Option J, IsBinary (y u v)) (u v : Bool ⊕ J) :
    IsBinary (optFlowToImmediate y u v) := by
  rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩ <;>
    rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨k, rfl⟩
  · exact isBinary_zero
  · exact hy none none
  · exact hy none (some k)
  · exact isBinary_zero
  · exact isBinary_zero
  · exact isBinary_zero
  · exact isBinary_zero
  · exact hy (some j) none
  · exact hy (some j) (some k)

private lemma sum_option_eq {R : Type*} [Fintype J] [AddCommMonoid R] (f : Option J → R) :
    (∑ k : Option J, f k) = f none + ∑ k : J, f (some k) :=
  Fintype.sum_option f

/-- Bridge between `(3a)-(3e)` (`IsSubproblemY`) and `Scheduling.IsImmediateFlow` on `Bool ⊕ J`. -/
theorem isSubproblemY_iff_isImmediateFlow [Fintype J] {x : J → M → ℝ}
    {y : Option J → Option J → ℝ} {m : M} :
    IsSubproblemY x y m ↔
      (∀ u v : Option J, IsBinary (y u v)) ∧
        IsImmediateFlow (fun j ↦ x j m) (optFlowToImmediate y) := by
  rw [isSubproblemY_iff, isImmediateFlow_iff]
  constructor
  · rintro ⟨hbin, hpred, hsucc, hdummy1, hdummy2, hloop⟩
    refine ⟨hbin, fun u ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
    · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
      · rfl
      · rfl
      · exact hloop j
    · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩ <;> rfl
    · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨k, rfl⟩ <;> rfl
    · rw [Scheduling.sum_network]
      have h0 : optFlowToImmediate y sourceNode sourceNode = 0 := rfl
      rw [h0, zero_add]
      simpa [sum_option_eq] using hdummy1
    · rw [Scheduling.sum_network]
      have h0 : optFlowToImmediate y sourceNode sinkNode = y none none := rfl
      have h1 : optFlowToImmediate y sinkNode sinkNode = 0 := rfl
      rw [h0, h1, add_zero]
      simpa [sum_option_eq] using hdummy2
    · constructor
      · rw [Scheduling.sum_network]
        have h0 : optFlowToImmediate y (Sum.inr j) sourceNode = 0 := rfl
        have h1 : optFlowToImmediate y (Sum.inr j) sinkNode = y (some j) none := rfl
        rw [h0, h1, zero_add]
        simpa [sum_option_eq, add_comm] using hpred j
      · rw [Scheduling.sum_network]
        have h0 : optFlowToImmediate y sourceNode (Sum.inr j) = y none (some j) := rfl
        have h1 : optFlowToImmediate y sinkNode (Sum.inr j) = 0 := rfl
        rw [h0, h1, add_zero]
        simpa [sum_option_eq] using hsucc j
  · rintro ⟨hbin, hself, _, _, hsrc, hsnk, hdeg⟩
    refine ⟨hbin, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
    · have h := (hdeg j).1
      rw [Scheduling.sum_network] at h
      have h0 : optFlowToImmediate y (Sum.inr j) sourceNode = 0 := rfl
      rw [h0, zero_add] at h
      simpa [sum_option_eq, add_comm] using h
    · have h := (hdeg k).2
      rw [Scheduling.sum_network] at h
      have h1 : optFlowToImmediate y sinkNode (Sum.inr k) = 0 := rfl
      rw [h1, add_zero] at h
      simpa [sum_option_eq] using h
    · rw [Scheduling.sum_network] at hsrc
      have h0 : optFlowToImmediate y sourceNode sourceNode = 0 := rfl
      rw [h0, zero_add] at hsrc
      simpa [sum_option_eq] using hsrc
    · rw [Scheduling.sum_network] at hsnk
      have h1 : optFlowToImmediate y sinkNode sinkNode = 0 := rfl
      rw [h1, add_zero] at hsnk
      simpa [sum_option_eq] using hsnk
    · exact hself (Sum.inr j)

private lemma sum_eq_single_of_binary_eq_one {α : Type*} [Fintype α]
    {f g : α → ℝ} (hfbin : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a = 1) {a₀ : α}
    (ha₀ : f a₀ = 1) :
    (∀ a ≠ a₀, f a = 0) ∧ (∑ a : α, g a * f a = g a₀) := by
  classical
  have hzero : ∀ a ≠ a₀, f a = 0 := by
    intro a hne
    by_contra hnz
    have ha1 : f a = 1 := (hfbin a).eq_one_of_ne_zero hnz
    have hpair : f a₀ + f a ≤ ∑ x : α, f x :=
      Finset.add_le_sum (fun x _ ↦ (hfbin x).nonneg) (Finset.mem_univ a₀) (Finset.mem_univ a)
        hne.symm
    linarith
  refine ⟨hzero, ?_⟩
  rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ by rw [hzero a hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ a₀) h), ha₀, mul_one]

private lemma sum_option_u_eq_single {P : MachineSchedulingProblem J M Ω} [Fintype J]
    {ω : Ω} {y u : Option J → Option J → ℝ} (hybin : ∀ a b, IsBinary (y a b))
    (hu : P.IsSCFSubproblem ω y u) :
    (∀ a : Option J, ∑ b : Option J, y a b = 1 → ∀ b₀ : Option J, y a b₀ = 1 →
      ∑ b : Option J, u a b = u a b₀) ∧
    (∀ b : Option J, ∑ a : Option J, y a b = 1 → ∀ a₀ : Option J, y a₀ b = 1 →
      ∑ a : Option J, u a b = u a₀ b) := by
  classical
  constructor
  · intro a hsum b₀ hb₀
    obtain ⟨hz, _⟩ := sum_eq_single_of_binary_eq_one (g := fun _ ↦ 1) (hybin a) hsum hb₀
    refine Finset.sum_eq_single b₀ (fun b _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ b₀) h)
    have hle := hu.2.1 a b
    have hge := hu.2.2 a b
    rw [hz b hne, mul_zero] at hle
    linarith
  · intro b hsum a₀ ha₀
    obtain ⟨hz, _⟩ := sum_eq_single_of_binary_eq_one (g := fun _ ↦ 1) (fun a ↦ hybin a b) hsum ha₀
    refine Finset.sum_eq_single a₀ (fun a _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a₀) h)
    have hle := hu.2.1 a b
    have hge := hu.2.2 a b
    rw [hz a hne, mul_zero] at hle
    linarith

private lemma scf_step_eq [Fintype J] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {x : J → M → ℝ} {y u : Option J → Option J → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hy : IsSubproblemY x y m) (hu : P.IsSCFSubproblem ω y u)
    {a : J} {b : Option J} (hyab : y (some a) b = 1) :
    (∑ l : Option J, u l (some a)) + (P.execTime ω a + P.setupTime ω a b) =
      u (some a) b := by
  classical
  have hxa : x a m = 1 := by
    have hge : 1 ≤ x a m := by
      rw [← hy.2.1 a]
      exact hyab ▸ Finset.single_le_sum (fun k _ ↦ (hy.1 (some a) k).nonneg) (Finset.mem_univ b)
    exact (hx a).eq_one_of_ne_zero (by linarith)
  have hsum_a : ∑ k : Option J, y (some a) k = 1 := by rw [hy.2.1 a, hxa]
  have huout := (sum_option_u_eq_single hy.1 hu).1 (some a) hsum_a b hyab
  obtain ⟨hyz, _⟩ := sum_eq_single_of_binary_eq_one (g := fun _ ↦ 1) (hy.1 (some a)) hsum_a hyab
  have hrhs : (∑ k : Option J, y (some a) k * (P.execTime ω a + P.setupTime ω a k)) =
      P.execTime ω a + P.setupTime ω a b := by
    rw [Finset.sum_eq_single b (fun k _ hne ↦ by rw [hyz k hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ b) h), hyab, one_mul]
  have hcons := hu.1 a
  rw [huout, hrhs] at hcons
  linarith

private lemma scf_chain_potential_step [Fintype J] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {x : J → M → ℝ} {y u : Option J → Option J → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hy : IsSubproblemY x y m) (hu : P.IsSCFSubproblem ω y u) :
    ∀ a b : J, a ≠ b → y (some a) (some b) = 1 →
      (∑ l : Option J, u l (some a)) + (P.execTime ω a + P.setupTime ω a (some b)) ≤
        (∑ l : Option J, u l (some b)) := by
  intro a b _ hyab
  have hxb : x b m = 1 := by
    have hge : 1 ≤ x b m := by
      rw [← hy.2.2.1 b]
      exact hyab ▸ Finset.single_le_sum (fun l _ ↦ (hy.1 l (some b)).nonneg)
        (Finset.mem_univ (some a))
    exact (hx b).eq_one_of_ne_zero (by linarith)
  have hsum_b : ∑ l : Option J, y l (some b) = 1 := by rw [hy.2.2.1 b, hxb]
  have huin := (sum_option_u_eq_single hy.1 hu).2 (some b) hsum_b (some a) hyab
  rw [huin]
  exact le_of_eq (scf_step_eq hx hy hu hyab)

private lemma seqPrefixTime_take_le_pot_add {J : Type*} (exec : J → ℝ)
    (setup : J → Option J → ℝ) (pot : J → ℝ) (L : List J)
    (hpot0 : ∀ j : J, 0 ≤ pot j)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length),
      pot L[i] + exec L[i] + setup L[i] (some L[i + 1]) ≤ pot L[i + 1]) :
    ∀ (i : ℕ) (hi : i < L.length),
      seqPrefixTime exec setup (L.take (i + 1)) ≤ pot L[i] + exec L[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    cases L with
    | nil => simp at hi
    | cons a as =>
      have ht1 : (a :: as).take 1 = [a] := rfl
      rw [ht1, List.getElem_cons_zero, seqPrefixTime_singleton]
      linarith [hpot0 a]
  | succ i ih =>
    intro hi
    have hi0 : i < L.length := by omega
    have hne : L.take (i + 1) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp [Nat.min_eq_left (by omega : i + 1 ≤ L.length)] at hl
    have htake : L.take (i + 2) = L.take (i + 1) ++ [L[i + 1]] := by
      simp [List.take_add_one, hi]
    rw [htake, seqPrefixTime_concat_ne_nil exec setup hne L[i + 1]]
    have hlast : (L.take (i + 1)).getLast hne = L[i] := by
      have hlen : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      rw [List.getLast_eq_getElem hne]
      simp only [List.getElem_take]
      congr 1; omega
    rw [hlast]
    linarith [ih hi0, hstep i hi]

private lemma chain_seq_le_avail_of_pot {J : Type*} (exec : J → ℝ) (setup : J → Option J → ℝ)
    (pot : J → ℝ) (avail : ℝ) (L : List J) (havail : 0 ≤ avail)
    (hpot0 : ∀ j : J, 0 ≤ pot j)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length),
      pot L[i] + exec L[i] + setup L[i] (some L[i + 1]) ≤ pot L[i + 1])
    (hlast : ∀ (hL : L ≠ []), pot (L.getLast hL) + exec (L.getLast hL) +
      setup (L.getLast hL) none ≤ avail) :
    seqTime exec setup L ≤ avail := by
  cases L with
  | nil => simpa using havail
  | cons j js =>
    have hne : j :: js ≠ [] := List.cons_ne_nil j js
    have hlen : (j :: js).length - 1 < (j :: js).length := by simp
    have hpref := seqPrefixTime_take_le_pot_add exec setup pot (j :: js) hpot0 hstep
      ((j :: js).length - 1) hlen
    have htake_all : (j :: js).take ((j :: js).length - 1 + 1) = j :: js := by
      have h1 : (j :: js).length - 1 + 1 = (j :: js).length := by simp
      rw [h1, List.take_length]
    rw [htake_all] at hpref
    rw [seqTime_eq_prefix_add_setup hne, List.getLast_eq_getElem hne]
    have hl := hlast hne
    rw [List.getLast_eq_getElem hne] at hl
    linarith

private lemma mem_eq_getElem_of_eq {J : Type*} {L : List J} {j : J} (hj : j ∈ L)
    [DecidableEq J] : L[L.idxOf j]'(List.idxOf_lt_length_iff.mpr hj) = j :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hj)

private lemma idxOf_eq_of_getElem {J : Type*} {L : List J} (hL : L.Nodup)
    {i : ℕ} (hi : i < L.length) [DecidableEq J] : L.idxOf L[i] = i :=
  hL.idxOf_getElem i hi

/-- **SCF Equivalence Theorem**: under binary assignment `x_{·m}`, nonnegativity `0 ≤ T, t, d`,
and strictly positive task-to-task step durations `0 < t_j^ω + d_{jk}^ω` (`j ≠ k`), feasibility of
the SCF subproblem `(3)-(4)` is equivalent to existence of a duplicate-free job sequence `L` of
`{j | x_{jm} = 1}` with total time `seqTime ≤ T`. -/
theorem isMachineSCFScheduleFeasible_iff_seq [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j) (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) :
    P.IsMachineSCFScheduleFeasible ω x m ↔ P.IsMachineSeqFeasible ω x m := by
  classical
  constructor
  · rintro ⟨y, u, hy, hu⟩
    have hflow := (isSubproblemY_iff_isImmediateFlow.mp hy).2
    have hy'bin := optFlowToImmediate_isBinary hy.1
    let pot : J → ℝ := fun j ↦ ∑ l : Option J, u l (some j)
    have hpot_step : ∀ j k : J, j ≠ k →
        optFlowToImmediate y (Sum.inr j) (Sum.inr k) = 1 →
          pot j + (P.execTime ω j + P.setupTime ω j (some k)) ≤ pot k :=
      fun j k hne hj ↦ scf_chain_potential_step hx hy hu j k hne hj
    obtain ⟨L, hLnodup, hLmem, _, _, hlastArc, hstepArc, _⟩ :=
      hflow.exists_chain hy'bin hpos hpot_step
    refine ⟨L, hLnodup, hLmem, chain_seq_le_avail_of_pot (P.execTime ω) (P.setupTime ω) pot
      P.avail L hT (fun j ↦ Finset.sum_nonneg fun l _ ↦ hu.2.2 l (some j)) ?_ ?_⟩
    · intro i hi
      have h1 : y (some L[i]) (some L[i + 1]) = 1 := hstepArc i hi
      have hne : L[i] ≠ L[i + 1] :=
        (hLnodup.getElem_inj_iff.ne).mpr (by omega)
      linarith [hpot_step L[i] L[i + 1] hne h1]
    · intro hL
      have h1 : y (some (L.getLast hL)) none = 1 := hlastArc hL
      have hstep := scf_step_eq hx hy hu h1
      have hle : u (some (L.getLast hL)) none ≤ P.avail := by
        simpa [h1] using hu.2.1 (some (L.getLast hL)) none
      linarith
  · rintro ⟨L, hLnodup, hLmem, hseq⟩
    let y : Option J → Option J → ℝ := immediateFlowToOpt (yOfChain L)
    let u : Option J → Option J → ℝ := fun a b ↦
      match a, b with
      | some j, some k =>
        if hjk : y (some j) (some k) = 1 ∧ j ∈ L then
          seqPrefixTime (P.execTime ω) (P.setupTime ω) (L.take (L.idxOf j + 1)) +
            P.setupTime ω j (some k)
        else 0
      | some j, none => if y (some j) none = 1 then seqTime (P.execTime ω) (P.setupTime ω) L else 0
      | _, _ => 0
    have hy' : optFlowToImmediate y = yOfChain L := by
      funext a b
      rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr a with rfl | rfl | ⟨j, rfl⟩ <;>
        rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr b with rfl | rfl | ⟨k, rfl⟩
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sourceNode_right L _)).symm
      · rfl
      · rfl
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sourceNode_right L _)).symm
      · rfl
      · rfl
    have hySub : IsSubproblemY x y m := by
      rw [isSubproblemY_iff_isImmediateFlow, hy']
      refine ⟨fun a b ↦ ?_, ?_⟩
      · rcases a with _ | j <;> rcases b with _ | k <;>
          exact Scheduling.isBinary_yOfChain L _ _
      · have hxEq : (fun j ↦ x j m) = xOfChain L := funext fun j ↦ by
          rcases hx j with h0 | h1
          · rw [h0, (Scheduling.xOfChain_eq_zero_iff (L := L)).mpr
              (fun hj ↦ by linarith [(hLmem j).mp hj])]
          · rw [h1, (Scheduling.xOfChain_eq_one_iff (L := L)).mpr ((hLmem j).mpr h1)]
        rw [hxEq]
        exact (Scheduling.isImmediateFlow_chainToFlow hLnodup).2.2
    refine ⟨y, u, hySub, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ L
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
        have hidx : L.idxOf L[i] = i := idxOf_eq_of_getElem hLnodup hi
        have hin : ∑ k : Option J, u k (some L[i]) =
            if h0i : i = 0 then 0
            else seqPrefixTime (P.execTime ω) (P.setupTime ω) (L.take i) +
              P.setupTime ω L[i - 1] (some L[i]) := by
          split_ifs with h0i
          · subst h0i
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rcases k with _ | a
            · rfl
            · dsimp [u]; split_ifs with ha
              · have harc : IsChainArc L (Sum.inr a) (Sum.inr L[0]) :=
                  Scheduling.yOfChain_eq_one_iff.mp ha.1
                obtain ⟨r, hr, ha1, ha2⟩ := isChainArc_inr_inr_iff_getElem.mp harc
                have h0r : r + 1 = 0 := (hLnodup.getElem_inj_iff).mp ha2
                omega
              · rfl
          · have hiprev : i - 1 < L.length := by omega
            have harc_prev : y (some L[i - 1]) (some L[i]) = 1 :=
              Scheduling.yOfChain_eq_one_iff.mpr (isChainArc_inr_inr_iff_getElem.mpr
                ⟨i - 1, by omega, rfl, by congr 1; omega⟩)
            rw [Finset.sum_eq_single (some L[i - 1])]
            · have hidxp : L.idxOf L[i - 1] = i - 1 := idxOf_eq_of_getElem hLnodup hiprev
              have hmemp : L[i - 1] ∈ L := List.getElem_mem hiprev
              dsimp [u]
              simp only [harc_prev, hmemp, and_self, ↓reduceIte, hidxp,
                show i - 1 + 1 = i by omega]
            · intro k _ hne
              rcases k with _ | a
              · rfl
              · dsimp [u]; split_ifs with ha
                · exfalso; apply hne; congr 1
                  have harc : IsChainArc L (Sum.inr a) (Sum.inr L[i]) :=
                    Scheduling.yOfChain_eq_one_iff.mp ha.1
                  obtain ⟨r, hr, rfl, ha2⟩ := isChainArc_inr_inr_iff_getElem.mp harc
                  have hri : r + 1 = i := (hLnodup.getElem_inj_iff).mp ha2
                  congr 1; omega
                · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
        have hout_y : ∀ k : Option J, y (some L[i]) k = 1 →
            k = if hi1 : i + 1 < L.length then some L[i + 1] else none := by
          intro k hk
          split_ifs with hi1
          · rcases k with _ | b
            · exfalso
              have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hlast := (isChainArc_sinkNode_iff_of_ne_nil hne).mp
                (Scheduling.yOfChain_eq_one_iff.mp hk)
              have hLlast := List.getLast_eq_getElem hne
              have : i = L.length - 1 := (hLnodup.getElem_inj_iff).mp (by
                have h := Sum.inr.inj hlast; rw [hLlast] at h; exact h)
              omega
            · have harc : IsChainArc L (Sum.inr L[i]) (Sum.inr b) :=
                Scheduling.yOfChain_eq_one_iff.mp hk
              obtain ⟨r, hr, ha1, rfl⟩ := isChainArc_inr_inr_iff_getElem.mp harc
              have hir : i = r := (hLnodup.getElem_inj_iff).mp ha1.symm
              subst hir; rfl
          · have hilast : i + 1 = L.length := by omega
            rcases k with _ | b
            · rfl
            · exfalso
              have harc : IsChainArc L (Sum.inr L[i]) (Sum.inr b) :=
                Scheduling.yOfChain_eq_one_iff.mp hk
              obtain ⟨r, hr, ha1, _⟩ := isChainArc_inr_inr_iff_getElem.mp harc
              have hir : i = r := (hLnodup.getElem_inj_iff).mp ha1.symm
              omega
        have hk0 : y (some L[i]) (if hi1 : i + 1 < L.length then some L[i + 1] else none) = 1 := by
          split_ifs with hi1
          · exact Scheduling.yOfChain_eq_one_iff.mpr (isChainArc_inr_inr_iff_getElem.mpr
              ⟨i, hi1, rfl, rfl⟩)
          · have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
            refine Scheduling.yOfChain_eq_one_iff.mpr
              ((isChainArc_sinkNode_iff_of_ne_nil hne).mpr ?_)
            congr 1; rw [List.getLast_eq_getElem hne]; congr 1; omega
        have hout : ∑ k : Option J, u (some L[i]) k =
            seqPrefixTime (P.execTime ω) (P.setupTime ω) (L.take (i + 1)) +
              P.setupTime ω L[i] (if hi1 : i + 1 < L.length then some L[i + 1] else none) := by
          rw [Finset.sum_eq_single
            (if hi1 : i + 1 < L.length then some L[i + 1] else none)]
          · split_ifs with hi1
            · dsimp [u]
              have hk0' : y (some L[i]) (some L[i + 1]) = 1 := by simpa [hi1] using hk0
              simp only [hk0', hj, and_self, ↓reduceIte, hidx]
            · dsimp [u]
              have hk0' : y (some L[i]) none = 1 := by simpa [hi1] using hk0
              simp only [hk0', ↓reduceIte]
              have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
              have htake : L.take (i + 1) = L := by
                rw [show i + 1 = L.length by omega, List.take_length]
              rw [htake, seqTime_eq_prefix_add_setup hne, List.getLast_eq_getElem hne]
              simp only [show L.length - 1 = i by omega]
          · intro k _ hne
            rcases k with _ | b
            · dsimp [u]; split_ifs with hk1
              · exact absurd (hout_y none hk1) hne
              · rfl
            · dsimp [u]; split_ifs with hk1
              · exact absurd (hout_y (some b) hk1.1) hne
              · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrhs : (∑ k : Option J, y (some L[i]) k *
            (P.execTime ω L[i] + P.setupTime ω L[i] k)) =
            P.execTime ω L[i] +
              P.setupTime ω L[i] (if hi1 : i + 1 < L.length then some L[i + 1] else none) := by
          have hsum_y : ∑ k : Option J, y (some L[i]) k = 1 := by
            rw [hySub.2.1 L[i], (hLmem L[i]).mp hj]
          have h1 := (sum_eq_single_of_binary_eq_one
            (g := fun k ↦ P.execTime ω L[i] + P.setupTime ω L[i] k)
            (hySub.1 (some L[i])) hsum_y hk0).2
          simpa [mul_comm] using h1
        rw [hout, hin, hrhs]
        by_cases h0i : i = 0
        · subst h0i
          simp only [↓reduceDIte]
          have htake1 : L.take 1 = [L[0]] := by
            cases L with | nil => simp at hi | cons a as => rfl
          rw [htake1, seqPrefixTime_singleton]; ring
        · simp only [h0i, ↓reduceDIte]
          have hne_take : L.take i ≠ [] := by
            intro h
            have hl := congrArg List.length h
            simp only [List.length_take, Nat.min_eq_left (by omega : i ≤ L.length)] at hl
            exact h0i hl
          have htake_s : L.take (i + 1) = L.take i ++ [L[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
          rw [htake_s, seqPrefixTime_concat_ne_nil _ _ hne_take]
          have hlast_t : (L.take i).getLast hne_take = L[i - 1] := by
            rw [List.getLast_eq_getElem hne_take]
            simp only [List.length_take_of_le (by omega : i ≤ L.length), List.getElem_take]
          rw [hlast_t]; ring
      · have hx0 : x j m = 0 := (hx j).eq_zero_of_ne_one fun h1 ↦ hj ((hLmem j).mpr h1)
        have hall0 : ∀ k : Option J, y (some j) k = 0 ∧ y k (some j) = 0 := fun k ↦
          ⟨(hySub.1 (some j) k).eq_zero_of_ne_one fun h1 ↦
            by have hle := Finset.single_le_sum (fun l _ ↦ (hySub.1 (some j) l).nonneg)
                (Finset.mem_univ k)
               linarith [hySub.2.1 j],
           (hySub.1 k (some j)).eq_zero_of_ne_one fun h1 ↦
            by have hle := Finset.single_le_sum (fun l _ ↦ (hySub.1 l (some j)).nonneg)
                (Finset.mem_univ k)
               linarith [hySub.2.2.1 j]⟩
        have hs1 : ∑ k : Option J, u (some j) k = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases k with _ | b <;> simp [u, (hall0 _).1]
        have hs2 : ∑ k : Option J, u k (some j) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases k with _ | a <;> simp [u, (hall0 _).2]
        have hs3 : ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(hall0 k).1, zero_mul]
        rw [hs1, hs2, hs3, sub_zero]
    · intro a b
      rcases a with _ | j <;> rcases b with _ | k
      · dsimp only [u]; exact mul_nonneg hT (hySub.1 none none).nonneg
      · dsimp only [u]; exact mul_nonneg hT (hySub.1 none (some k)).nonneg
      · dsimp [u]; split_ifs with hj
        · rw [hj, mul_one]; exact hseq
        · simp [mul_nonneg hT (hySub.1 (some j) none).nonneg]
      · dsimp [u]; split_ifs with hjk
        · rw [hjk.1, mul_one]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hjk.2
          have hidx : L.idxOf L[i] = i := idxOf_eq_of_getElem hLnodup hi
          have harc : IsChainArc L (Sum.inr L[i]) (Sum.inr k) :=
            Scheduling.yOfChain_eq_one_iff.mp hjk.1
          obtain ⟨r, hr, ha1, rfl⟩ := isChainArc_inr_inr_iff_getElem.mp harc
          have hir : i = r := (hLnodup.getElem_inj_iff).mp ha1.symm
          subst hir
          have htail := seqPrefixTime_take_add_setup_le_seqTime ht hd L i hr
          rw [hidx]
          exact htail.trans hseq
        · exact mul_nonneg hT (hySub.1 (some j) (some k)).nonneg
    · intro a b
      rcases a with _ | j <;> rcases b with _ | k
      · simp [u]
      · simp [u]
      · dsimp [u]; split_ifs
        · exact seqTime_nonneg ht hd L
        · exact le_rfl
      · dsimp [u]; split_ifs
        · exact add_nonneg (seqPrefixTime_nonneg ht hd _) (hd j (some k))
        · exact le_rfl
where
  seqPrefixTime_take_add_setup_le_seqTime {exec : J → ℝ} {setup : J → Option J → ℝ}
      (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) :
      ∀ (L : List J) (i : ℕ) (hi : i + 1 < L.length),
        seqPrefixTime exec setup (L.take (i + 1)) + setup L[i] (some L[i + 1]) ≤
          seqTime exec setup L
    | [], i, hi => by simp at hi
    | [_], i, hi => by simp at hi
    | a :: b :: rest, 0, hi => by
      have ht1 : (a :: b :: rest).take 1 = [a] := rfl
      rw [ht1, seqPrefixTime_singleton, seqTime_cons_cons]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      linarith [seqTime_nonneg hexec hsetup (b :: rest)]
    | a :: b :: rest, i + 1, hi => by
      have hi' : i + 1 < (b :: rest).length := by simp at hi ⊢; omega
      have ih := seqPrefixTime_take_add_setup_le_seqTime hexec hsetup (b :: rest) i hi'
      have htake : (a :: b :: rest).take (i + 1 + 1) = a :: b :: rest.take i := rfl
      rw [htake, seqPrefixTime_cons_cons, seqTime_cons_cons]
      have htake' : b :: rest.take i = (b :: rest).take (i + 1) := rfl
      rw [htake']
      simp only [List.getElem_cons_succ] at ih ⊢
      linarith

private lemma seqPrefixTime_take_le_seqTime {J : Type*} {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) :
    ∀ (L : List J) (i : ℕ), i < L.length →
      seqPrefixTime exec setup (L.take (i + 1)) ≤ seqTime exec setup L
  | [], i, hi => by simp at hi
  | [a], i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [show ([a] : List J).take (0 + 1) = [a] from rfl, seqPrefixTime_singleton, seqTime_singleton]
    linarith [hsetup a none]
  | a :: b :: rest, 0, hi => by
    have ht1 : (a :: b :: rest).take 1 = [a] := rfl
    rw [ht1, seqPrefixTime_singleton, seqTime_cons_cons]
    linarith [hsetup a (some b), seqTime_nonneg hexec hsetup (b :: rest)]
  | a :: b :: rest, i + 1, hi => by
    have hi' : i < (b :: rest).length := by simp at hi ⊢; omega
    have ih := seqPrefixTime_take_le_seqTime hexec hsetup (b :: rest) i hi'
    have htake : (a :: b :: rest).take (i + 1 + 1) = a :: b :: rest.take i := rfl
    rw [htake, seqPrefixTime_cons_cons, seqTime_cons_cons]
    have htake' : b :: rest.take i = (b :: rest).take (i + 1) := rfl
    rw [htake']
    linarith [hexec a, hsetup a (some b)]

private lemma seqPrefixTime_take_sub_exec_nonneg {J : Type*} {exec : J → ℝ}
    {setup : J → Option J → ℝ} (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) :
    ∀ (L : List J) (i : ℕ) (hi : i < L.length),
      0 ≤ seqPrefixTime exec setup (L.take (i + 1)) - exec L[i]
  | [], i, hi => by simp at hi
  | a :: as, 0, hi => by
    have ht1 : (a :: as).take 1 = [a] := rfl
    simp [ht1]
  | a :: b :: rest, i + 1, hi => by
    have hi' : i < (b :: rest).length := by simp at hi ⊢; omega
    have ih := seqPrefixTime_take_sub_exec_nonneg hexec hsetup (b :: rest) i hi'
    have htake : (a :: b :: rest).take (i + 1 + 1) = a :: b :: rest.take i := rfl
    rw [htake, seqPrefixTime_cons_cons]
    have htake' : b :: rest.take i = (b :: rest).take (i + 1) := rfl
    rw [htake']
    simpa [List.getElem_cons_succ, add_sub_assoc] using
      add_nonneg (add_nonneg (hexec a) (hsetup a (some b))) ih

/-- **MTZ Equivalence Theorem**: under binary assignment `x_{·m}`, nonnegativity `0 ≤ T, t, d`,
strictly positive step durations `0 < t_j^ω + d_{jk}^ω` (`j ≠ k`), and big-`M` sufficiency
`T + t_j^ω + d_{jk}^ω ≤ M`, feasibility of the MTZ subproblem `(App. A)` is equivalent to
existence of a duplicate-free job sequence `L` of `{j | x_{jm} = 1}` with `seqTime ≤ T`. -/
theorem isMachineMTZScheduleFeasible_iff_seq [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j) (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : ∀ (j : J) (k : Option J), P.avail + P.execTime ω j + P.setupTime ω j k ≤ P.bigM) :
    P.IsMachineMTZScheduleFeasible ω x m ↔ P.IsMachineSeqFeasible ω x m := by
  classical
  constructor
  · rintro ⟨y, v, hy, hv⟩
    have hflow := (isSubproblemY_iff_isImmediateFlow.mp hy).2
    have hy'bin := optFlowToImmediate_isBinary hy.1
    let pot : J → ℝ := fun j ↦ v (some j)
    have hpot_step : ∀ j k : J, j ≠ k →
        optFlowToImmediate y (Sum.inr j) (Sum.inr k) = 1 →
          pot j + (P.execTime ω j + P.setupTime ω j (some k)) ≤ pot k := by
      intro j k _ h1
      have hmtz := hv.1 j (some k)
      have h1' : y (some j) (some k) = 1 := h1
      rw [h1', sub_self, mul_zero] at hmtz
      linarith
    obtain ⟨L, hLnodup, hLmem, _, _, hlastArc, hstepArc, _⟩ :=
      hflow.exists_chain hy'bin hpos hpot_step
    refine ⟨L, hLnodup, hLmem, chain_seq_le_avail_of_pot (P.execTime ω) (P.setupTime ω) pot
      P.avail L hT (fun j ↦ (hv.2 (some j)).1) ?_ ?_⟩
    · intro i hi
      have h1 : y (some L[i]) (some L[i + 1]) = 1 := hstepArc i hi
      have hne : L[i] ≠ L[i + 1] := (hLnodup.getElem_inj_iff.ne).mpr (by omega)
      linarith [hpot_step L[i] L[i + 1] hne h1]
    · intro hL
      have h1 : y (some (L.getLast hL)) none = 1 := hlastArc hL
      have hmtz := hv.1 (L.getLast hL) none
      rw [h1, sub_self, mul_zero] at hmtz
      linarith [(hv.2 none).2]
  · rintro ⟨L, hLnodup, hLmem, hseq⟩
    let y : Option J → Option J → ℝ := immediateFlowToOpt (yOfChain L)
    let v : Option J → ℝ := fun a ↦
      match a with
      | none => seqTime (P.execTime ω) (P.setupTime ω) L
      | some j =>
        if j ∈ L then
          seqPrefixTime (P.execTime ω) (P.setupTime ω) (L.take (L.idxOf j + 1)) - P.execTime ω j
        else 0
    have hy' : optFlowToImmediate y = yOfChain L := by
      funext a b
      rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr a with rfl | rfl | ⟨j, rfl⟩ <;>
        rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr b with rfl | rfl | ⟨k, rfl⟩
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sourceNode_right L _)).symm
      · rfl
      · rfl
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sinkNode_left L _)).symm
      · exact (Scheduling.yOfChain_eq_zero_iff.mpr
          (Scheduling.not_isChainArc_sourceNode_right L _)).symm
      · rfl
      · rfl
    have hySub : IsSubproblemY x y m := by
      rw [isSubproblemY_iff_isImmediateFlow, hy']
      refine ⟨fun a b ↦ ?_, ?_⟩
      · rcases a with _ | j <;> rcases b with _ | k <;> exact Scheduling.isBinary_yOfChain L _ _
      · have hxEq : (fun j ↦ x j m) = xOfChain L := funext fun j ↦ by
          rcases hx j with h0 | h1
          · rw [h0, (Scheduling.xOfChain_eq_zero_iff (L := L)).mpr
              (fun hj ↦ by linarith [(hLmem j).mp hj])]
          · rw [h1, (Scheduling.xOfChain_eq_one_iff (L := L)).mpr ((hLmem j).mpr h1)]
        rw [hxEq]
        exact (Scheduling.isImmediateFlow_chainToFlow hLnodup).2.2
    have hvBound : ∀ a : Option J, 0 ≤ v a ∧ v a ≤ P.avail := by
      intro a
      rcases a with _ | j
      · exact ⟨seqTime_nonneg ht hd L, hseq⟩
      · dsimp [v]; split_ifs with hj
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
          rw [idxOf_eq_of_getElem hLnodup hi]
          refine ⟨seqPrefixTime_take_sub_exec_nonneg ht hd L i hi, ?_⟩
          have hle := seqPrefixTime_take_le_seqTime ht hd L i hi
          linarith [ht L[i], hseq]
        · exact ⟨le_rfl, hT⟩
    refine ⟨y, v, hySub, ?_, hvBound⟩
    intro j k
    rcases hySub.1 (some j) k with h0 | h1
    · rw [h0, sub_zero, mul_one]
      linarith [(hvBound (some j)).2, (hvBound k).1, hM j k]
    · rw [h1, sub_self, mul_zero]
      rcases k with _ | b
      · have hj : j ∈ L := (hLmem j).mpr (by
          have hge : 1 ≤ x j m := by
            rw [← hySub.2.1 j]
            exact h1 ▸ Finset.single_le_sum (fun l _ ↦ (hySub.1 (some j) l).nonneg)
              (Finset.mem_univ none)
          exact (hx j).eq_one_of_ne_zero (by linarith))
        have hne : L ≠ [] := List.ne_nil_of_mem hj
        have harc : IsChainArc L (Sum.inr j) sinkNode := Scheduling.yOfChain_eq_one_iff.mp h1
        have hlast := (isChainArc_sinkNode_iff_of_ne_nil hne).mp harc
        have hjlast : j = L.getLast hne := Sum.inr.inj hlast
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hj
        have hilast : i = L.length - 1 := by
          rw [List.getLast_eq_getElem hne] at hjlast
          exact (hLnodup.getElem_inj_iff).mp (heq.trans hjlast)
        have hidx : L.idxOf j = L.length - 1 := by
          rw [← heq, idxOf_eq_of_getElem hLnodup hi, hilast]
        have htake : L.take (L.idxOf j + 1) = L := by
          rw [hidx, show L.length - 1 + 1 = L.length by omega, List.take_length]
        dsimp [v]
        simp only [hj, ↓reduceIte, htake, seqTime_eq_prefix_add_setup hne, ← hjlast]
        ring_nf; exact le_rfl
      · have harc : IsChainArc L (Sum.inr j) (Sum.inr b) := Scheduling.yOfChain_eq_one_iff.mp h1
        obtain ⟨i, hi, rfl, rfl⟩ := isChainArc_inr_inr_iff_getElem.mp harc
        have hmem1 : L[i] ∈ L := List.getElem_mem (by omega)
        have hmem2 : L[i + 1] ∈ L := List.getElem_mem hi
        have hidx1 : L.idxOf L[i] = i := idxOf_eq_of_getElem hLnodup (by omega)
        have hidx2 : L.idxOf L[i + 1] = i + 1 := idxOf_eq_of_getElem hLnodup hi
        have hne1 : L.take (i + 1) ≠ [] := by
          intro h
          have hl := congrArg List.length h
          simp [Nat.min_eq_left (by omega : i + 1 ≤ L.length)] at hl
        have htake2 : L.take (i + 1 + 1) = L.take (i + 1) ++ [L[i + 1]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        have hlast1 : (L.take (i + 1)).getLast hne1 = L[i] := by
          rw [List.getLast_eq_getElem hne1]
          simp only [List.length_take_of_le (by omega : i + 1 ≤ L.length), List.getElem_take,
            Nat.add_sub_cancel]
        dsimp [v]
        simp only [hmem1, hmem2, ↓reduceIte, hidx1, hidx2, htake2,
          seqPrefixTime_concat_ne_nil _ _ hne1 L[i + 1], hlast1]
        ring_nf; exact le_rfl

/-- Equivalence between SCF `(3)-(4)` and MTZ `(App. A)` subproblem feasibility under the same
standing conditions. -/
theorem isMachineSCFScheduleFeasible_iff_mtz [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j) (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : ∀ (j : J) (k : Option J), P.avail + P.execTime ω j + P.setupTime ω j k ≤ P.bigM) :
    P.IsMachineSCFScheduleFeasible ω x m ↔ P.IsMachineMTZScheduleFeasible ω x m :=
  (isMachineSCFScheduleFeasible_iff_seq hx hT ht hd hpos).trans
    (isMachineMTZScheduleFeasible_iff_seq hx hT ht hd hpos hM).symm

end SubproblemEquivalence

end Papers.arxiv_2504_20889

