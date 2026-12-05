module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad-Kalbasi, Shahrokh Valaee,
   "Energy-Efficient UAV Replacement in Software-Defined UAV Networks", arXiv:2504.07500 (v1),
   https://arxiv.org/abs/2504.07500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07500.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Heuristic Flow-Score Scheduling Algorithm and Complexity Analysis

This module formalizes Section IV (`\label{heusec}`) of Mohammad Javad-Kalbasi and Shahrokh Valaee,
*"Energy-Efficient UAV Replacement in Software-Defined UAV Networks"*, arXiv:2504.07500v1.
It defines the intrinsic UAV replacement time $H_j$, the flow priority score $S_i$ (Definition 4),
the descending-score heuristic handover schedule condition, an executable step-counted merge sort
and executable step-counted implementation of Algorithm 1, functional correctness of the produced
schedule, and Proposition 1 establishing the
$\mathcal{O}\left(n\log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|\right)$
time complexity bound both with an explicit universal constant and via `Asymptotics.IsBigO`.

All proofs are carried out under standard Lean axioms.

## Main declarations

* `uavReplacementTime`, `uavReplacementTime_le_uavOutOfServiceTime`,
  `sum_uavReplacementTime_mul_power_le_scheduleHoveringEnergy`,
  `sum_uavReplacementTime_eq_sum_card_flowUAVs_mul`:
  the intrinsic UAV replacement processing time $H_j \triangleq \sum_{i \in \Lambda_j} T_i$, its
  schedule-independent lower bound on out-of-service times and hovering energy, and its double-sum
  identity.
* `flowScore`, `flowScore_const_power`, `flowScore_smul_power`, `sum_mul_flowScore_eq`,
  `sum_mul_flowScore_eq_sum_power`:
  the flow priority score $S_i \triangleq \sum_{j \in \Delta_i} P_j / H_j$ (in $\mathrm{J/s^2}$)
  and the duration-weighted conservation law $\sum_{i=1}^n T_i S_i = \sum_{j : \Lambda_j \neq
  \emptyset} P_j$.
* `IsAlgorithm1Schedule`, `algorithm1Schedule`, `isAlgorithm1Schedule_algorithm1Schedule`,
  `exists_isAlgorithm1Schedule`:
  the descending-score schedule specification and canonical existence via sorting.
* `mergeWithCost`, `mergeWithCost_perm`, `mergeWithCost_cost_le`, `mergeWithCost_pairwise`,
  `mergeSortWithCost`, `mergeSortWithCost_perm`, `mergeSortWithCost_pairwise`,
  `mergeSortWithCost_cost_le_nat`, `mergeSortWithCost_cost_le_real`:
  genuine executable step-counted merge sort with permutation, sortedness, and
  $\mathcal{O}(n \log n)$ step-count proofs.
* `sumListWithCost`, `alg1Step1Exec`, `alg1Step2Exec`, `alg1Step3Exec`, `alg1ExecSchedule`,
  `isAlgorithm1Schedule_alg1ExecSchedule`, `alg1ExecSteps`, `alg1ComplexityBound`,
  `alg1ExecSteps_le_general`, `alg1ExecSteps_le_seven_mul_bound`, `proposition_1_alg1_isBigO`:
  executable step-counted Algorithm 1, functional correctness proof, explicit universal constant
  step bound ($\le 7 \cdot \mathrm{alg1ComplexityBound}$), and canonical `Asymptotics.IsBigO`
  statement of Proposition 1.

## Source correspondence

* Section IV (`\label{heusec}`), Definition 4 (`\label{score}`): `uavReplacementTime`, `flowScore`,
  `sum_mul_flowScore_eq`, `sum_mul_flowScore_eq_sum_power`.
* Section IV, Algorithm 1: `IsAlgorithm1Schedule`, `algorithm1Schedule`,
  `isAlgorithm1Schedule_algorithm1Schedule`, `exists_isAlgorithm1Schedule`, `alg1Step1Exec`,
  `alg1Step2Exec`, `alg1Step3Exec`, `alg1ExecSchedule`, `isAlgorithm1Schedule_alg1ExecSchedule`.
* Section IV, Proposition 1 (`\label{lemcomplex}`): `mergeWithCost`, `mergeSortWithCost`,
  `mergeSortWithCost_cost_le_nat`, `mergeSortWithCost_cost_le_real`, `alg1ExecSteps`,
  `alg1Step1Ops`, `alg1Step2Ops`, `alg1Step3Ops`, `alg1ComplexityBound`,
  `alg1ComplexityBound_eq_two_mul_incidences`, `alg1ComplexityBound_le_nm`,
  `alg1ExecSteps_le_general`, `alg1ExecSteps_le_seven_mul_bound`, `proposition_1_alg1_isBigO`.
-/

public section

namespace Papers.arxiv_2504_07500

/-! ### Section IV: UAV Replacement Time $H_j$ and Flow Score $S_i$ (Definition 4) -/

/-- The total processing time $H_j \triangleq \sum_{i \in \Lambda_j} T_i$ of all flows passing
through the $j$-th UAV (the intrinsic replacement time of UAV $U_j$). -/
def uavReplacementTime {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ uavFlows passesThrough j, T i

/-- Unfolding lemma for `uavReplacementTime`. -/
theorem uavReplacementTime_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (j : Fin m) :
    uavReplacementTime passesThrough T j = ∑ i ∈ uavFlows passesThrough j, T i := by
  rfl

/-- Zero flow durations yield zero UAV replacement time. -/
@[simp, grind =]
theorem uavReplacementTime_zero_duration {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (j : Fin m) :
    uavReplacementTime passesThrough (fun _ ↦ 0) j = 0 := by
  rw [uavReplacementTime_def]
  simp

/-- When all flows have uniform handover duration `t`, `uavReplacementTime` equals
$|\Lambda_j| \cdot t$. -/
theorem uavReplacementTime_const_duration {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (t : ℝ) (j : Fin m) :
    uavReplacementTime passesThrough (fun _ ↦ t) j =
      ((uavFlows passesThrough j).card : ℝ) * t := by
  rw [uavReplacementTime_def]
  simp

/-- Nonnegativity of `uavReplacementTime` when all flow handover durations are nonnegative. -/
theorem uavReplacementTime_nonneg {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (hT : ∀ i : Fin n, 0 ≤ T i) (j : Fin m) :
    0 ≤ uavReplacementTime passesThrough T j := by
  rw [uavReplacementTime_def]
  exact Finset.sum_nonneg (fun i _ ↦ hT i)

/-- Strict positivity of `uavReplacementTime` when all flow handover durations are strictly positive
and at least one flow passes through UAV `j`. -/
theorem uavReplacementTime_pos {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (hT : ∀ i : Fin n, 0 < T i)
    {j : Fin m} (hj : (uavFlows passesThrough j).Nonempty) :
    0 < uavReplacementTime passesThrough T j := by
  rw [uavReplacementTime_def]
  exact Finset.sum_pos (fun i _ ↦ hT i) hj

/-- The replacement time $H_j$ of UAV `j` is nonzero whenever all flow handover durations are
strictly positive and $\Lambda_j$ is nonempty. -/
theorem uavReplacementTime_ne_zero_of_pos {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (hT : ∀ i : Fin n, 0 < T i)
    {j : Fin m} (hj : (uavFlows passesThrough j).Nonempty) :
    uavReplacementTime passesThrough T j ≠ 0 :=
  ne_of_gt (uavReplacementTime_pos passesThrough hT hj)

/-- For every flow handover schedule `σ` and nonnegative flow durations `T`, a UAV's out-of-service
time is at least its intrinsic replacement time $H_j = \sum_{i \in \Lambda_j} T_i$. -/
theorem uavReplacementTime_le_uavOutOfServiceTime {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} (hT : ∀ i : Fin n, 0 ≤ T i) (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    uavReplacementTime passesThrough T j ≤ uavOutOfServiceTime passesThrough T σ j := by
  rw [uavReplacementTime_def, uavOutOfServiceTime_def, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (uavFlows_subset_activeFlows passesThrough σ j) (fun i _ _ ↦ hT i)

/-- Schedule-independent lower bound on total hovering energy consumption: for every schedule `σ`
with nonnegative durations `T` and powers `P`, the total hovering energy is at least
$\sum_{j=1}^m H_j P_j$. -/
theorem sum_uavReplacementTime_mul_power_le_scheduleHoveringEnergy {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ} (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j)
    (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin m, uavReplacementTime passesThrough T j * P j) ≤
      scheduleHoveringEnergy passesThrough T P σ := by
  rw [scheduleHoveringEnergy_def]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right
    (uavReplacementTime_le_uavOutOfServiceTime passesThrough hT σ j) (hP j)

/-- The sum of UAV replacement times $\sum_{j=1}^m H_j$ equals $\sum_{i=1}^n |\Delta_i| T_i$. -/
theorem sum_uavReplacementTime_eq_sum_card_flowUAVs_mul {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough] (T : Fin n → ℝ) :
    (∑ j : Fin m, uavReplacementTime passesThrough T j) =
      ∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ) * T i := by
  simp_rw [uavReplacementTime_def]
  rw [← sum_flowUAVs_eq_sum_uavFlows passesThrough (fun i _ ↦ T i)]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- The heuristic priority score of flow $F_i$:
$S_i \triangleq \sum_{j \in \Delta_i} \frac{P_j}{H_j}$ (in $\mathrm{J/s^2}$). -/
noncomputable def flowScore {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ flowUAVs passesThrough i, P j / uavReplacementTime passesThrough T j

/-- Unfolding lemma for `flowScore`. -/
theorem flowScore_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (i : Fin n) :
    flowScore passesThrough T P i =
      ∑ j ∈ flowUAVs passesThrough i, P j / uavReplacementTime passesThrough T j := by
  rfl

/-- Zero UAV hovering powers yield zero flow score. -/
@[simp, grind =]
theorem flowScore_zero_power {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (i : Fin n) :
    flowScore passesThrough T (fun _ ↦ 0) i = 0 := by
  rw [flowScore_def]
  simp

/-- When all UAVs have uniform hovering power `p`, the flow score factors as
$S_i = \left(\sum_{j \in \Delta_i} \frac{1}{H_j}\right) p$. -/
theorem flowScore_const_power {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (p : ℝ) (i : Fin n) :
    flowScore passesThrough T (fun _ ↦ p) i =
      (∑ j ∈ flowUAVs passesThrough i, 1 / uavReplacementTime passesThrough T j) * p := by
  rw [flowScore_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scaling all UAV hovering powers by a constant factor `c` scales every flow score by `c`. -/
theorem flowScore_smul_power {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) (c : ℝ) (i : Fin n) :
    flowScore passesThrough T (fun j ↦ c * P j) i = c * flowScore passesThrough T P i := by
  rw [flowScore_def, flowScore_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Nonnegativity of `flowScore` when flow handover durations and UAV hovering powers are
nonnegative. -/
theorem flowScore_nonneg {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) (i : Fin n) :
    0 ≤ flowScore passesThrough T P i := by
  rw [flowScore_def]
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (hP j) (uavReplacementTime_nonneg passesThrough hT j)

/-- Strict positivity of `flowScore` when flow handover durations and UAV hovering powers are
strictly positive and flow `i` traverses at least one outgoing UAV. -/
theorem flowScore_pos {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 < T i) (hP : ∀ j : Fin m, 0 < P j)
    {i : Fin n} (hi : (flowUAVs passesThrough i).Nonempty) :
    0 < flowScore passesThrough T P i := by
  rw [flowScore_def]
  apply Finset.sum_pos _ hi
  intro j hj
  have hjNonempty : (uavFlows passesThrough j).Nonempty :=
    ⟨i, (mem_flowUAVs_iff_mem_uavFlows passesThrough i j).mp hj⟩
  exact div_pos (hP j) (uavReplacementTime_pos passesThrough hT hjNonempty)

/-- Duration-weighted flow score conservation identity: summing $T_i S_i$ over all flows $F_i$
recovers the sum of hovering powers $P_j$ over all outgoing UAVs with $\Lambda_j \neq \emptyset$
(provided $H_j \neq 0$ whenever $\Lambda_j \neq \emptyset$). -/
theorem sum_mul_flowScore_eq {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (P : Fin m → ℝ)
    (hH : ∀ j : Fin m, (uavFlows passesThrough j).Nonempty →
      uavReplacementTime passesThrough T j ≠ 0) :
    (∑ i : Fin n, T i * flowScore passesThrough T P i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (uavFlows passesThrough j).Nonempty), P j := by
  simp_rw [flowScore_def, Finset.mul_sum]
  rw [sum_flowUAVs_eq_sum_uavFlows passesThrough
    (fun i j ↦ T i * (P j / uavReplacementTime passesThrough T j))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · have hFactor :
        (∑ i ∈ uavFlows passesThrough j,
          T i * (P j / uavReplacementTime passesThrough T j)) =
        (∑ i ∈ uavFlows passesThrough j, T i) *
          (P j / uavReplacementTime passesThrough T j) := by
      rw [Finset.sum_mul]
    rw [hFactor, ← uavReplacementTime_def]
    exact mul_div_cancel₀ (P j) (hH j hj)
  · rw [Finset.not_nonempty_iff_eq_empty] at hj
    simp [hj]

/-- When all flow durations are strictly positive and every outgoing UAV is traversed by at least
one flow, $\sum_{i=1}^n T_i S_i = \sum_{j=1}^m P_j$. -/
theorem sum_mul_flowScore_eq_sum_power {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] {T : Fin n → ℝ} (P : Fin m → ℝ)
    (hT : ∀ i : Fin n, 0 < T i)
    (hNonempty : ∀ j : Fin m, (uavFlows passesThrough j).Nonempty) :
    (∑ i : Fin n, T i * flowScore passesThrough T P i) = ∑ j : Fin m, P j := by
  rw [sum_mul_flowScore_eq passesThrough P
    (fun j hj ↦ uavReplacementTime_ne_zero_of_pos passesThrough hT hj)]
  have hFilter :
      Finset.univ.filter (fun j : Fin m ↦ (uavFlows passesThrough j).Nonempty) = Finset.univ := by
    ext j
    simp [hNonempty j]
  rw [hFilter]

/-! ### Section IV: Heuristic Handover Algorithm Specification -/

/-- A flow handover schedule `σ : Equiv.Perm (Fin n)` is produced by the descending-score heuristic
algorithm if it hands over flows in non-increasing order of their scores $S_{\sigma(k)}$. -/
def IsAlgorithm1Schedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ →
    flowScore passesThrough T P (σ k₂) ≤ flowScore passesThrough T P (σ k₁)

/-- Unfolding equivalence for `IsAlgorithm1Schedule`. -/
theorem isAlgorithm1Schedule_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsAlgorithm1Schedule passesThrough T P σ ↔
      ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ →
        flowScore passesThrough T P (σ k₂) ≤ flowScore passesThrough T P (σ k₁) :=
  Iff.rfl

/-- `IsAlgorithm1Schedule` is equivalent to antitonicity of the scheduled score sequence
`k ↦ flowScore passesThrough T P (σ k)`. -/
theorem isAlgorithm1Schedule_iff_antitone {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsAlgorithm1Schedule passesThrough T P σ ↔
      Antitone (fun k : Fin n ↦ flowScore passesThrough T P (σ k)) :=
  Iff.rfl

/-- Under any heuristic schedule `σ`, if flow `i₁` has strictly higher score than flow `i₂`, then
flow `i₁` is handed over strictly before flow `i₂` (`σ.symm i₁ < σ.symm i₂`). -/
theorem IsAlgorithm1Schedule.step_lt_of_score_lt {n m : ℕ}
    {passesThrough : Fin n → Fin m → Prop} [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAlgorithm1Schedule passesThrough T P σ) {i₁ i₂ : Fin n}
    (hlt : flowScore passesThrough T P i₂ < flowScore passesThrough T P i₁) :
    σ.symm i₁ < σ.symm i₂ := by
  by_contra hNotLt
  have hle : σ.symm i₂ ≤ σ.symm i₁ := le_of_not_gt hNotLt
  have hScoreLe := hσ (σ.symm i₂) (σ.symm i₁) hle
  simp only [Equiv.apply_symm_apply] at hScoreLe
  exact not_lt_of_ge hScoreLe hlt

/-- Canonical descending-score flow handover schedule obtained by sorting the flow scores in
`OrderDual ℝ`. -/
noncomputable def algorithm1Schedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ OrderDual.toDual (flowScore passesThrough T P i))

/-- The canonical schedule `algorithm1Schedule` sorts the flows in descending order of their
scores $S_i$. -/
theorem isAlgorithm1Schedule_algorithm1Schedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (T : Fin n → ℝ) (P : Fin m → ℝ) :
    IsAlgorithm1Schedule passesThrough T P (algorithm1Schedule passesThrough T P) := by
  intro k₁ k₂ hle
  exact Tuple.monotone_sort
    (fun i : Fin n ↦ OrderDual.toDual (flowScore passesThrough T P i)) hle

/-- For every UAV replacement problem instance, there exists a flow handover schedule sorting the
flows in descending order of their scores $S_i$. -/
theorem exists_isAlgorithm1Schedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), IsAlgorithm1Schedule passesThrough T P σ :=
  ⟨algorithm1Schedule passesThrough T P,
    isAlgorithm1Schedule_algorithm1Schedule passesThrough T P⟩

/-! ### Executable Step-Counted Merge Sort -/

/-- Executable merge of two lists under a Boolean comparator `cmp`, returning the merged list
together with its exact primitive step count (one step per comparison/output and one base step). -/
def mergeWithCost {α : Type*} (cmp : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 1)
  | x :: xs, [] => (x :: xs, 1)
  | x :: xs, y :: ys =>
      if cmp x y then
        let r := mergeWithCost cmp xs (y :: ys)
        (x :: r.1, r.2 + 1)
      else
        let r := mergeWithCost cmp (x :: xs) ys
        (y :: r.1, r.2 + 1)

/-- The merged list produced by `mergeWithCost` is a permutation of `xs ++ ys`. -/
theorem mergeWithCost_perm {α : Type*} (cmp : α → α → Bool) :
    ∀ xs ys : List α, (mergeWithCost cmp xs ys).1.Perm (xs ++ ys)
  | [], ys => by simp [mergeWithCost]
  | x :: xs, [] => by simp [mergeWithCost]
  | x :: xs, y :: ys => by
      simp only [mergeWithCost]
      split_ifs
      · exact (mergeWithCost_perm cmp xs (y :: ys)).cons x
      · exact ((mergeWithCost_perm cmp (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- The merged list produced by `mergeWithCost` has length `xs.length + ys.length`. -/
theorem mergeWithCost_length {α : Type*} (cmp : α → α → Bool) (xs ys : List α) :
    (mergeWithCost cmp xs ys).1.length = xs.length + ys.length := by
  simpa [List.length_append] using (mergeWithCost_perm cmp xs ys).length_eq

/-- Exact linear upper bound on the step count of `mergeWithCost`:
`(mergeWithCost cmp xs ys).2 ≤ xs.length + ys.length + 1`. -/
theorem mergeWithCost_cost_le {α : Type*} (cmp : α → α → Bool) :
    ∀ xs ys : List α, (mergeWithCost cmp xs ys).2 ≤ xs.length + ys.length + 1
  | [], ys => by simp [mergeWithCost]
  | x :: xs, [] => by simp [mergeWithCost]
  | x :: xs, y :: ys => by
      simp only [mergeWithCost]
      split_ifs
      · have ih := mergeWithCost_cost_le cmp xs (y :: ys)
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := mergeWithCost_cost_le cmp (x :: xs) ys
        simp only [List.length_cons] at ih ⊢
        omega

/-- Under a total and transitive comparator `cmp`, `mergeWithCost` preserves `List.Pairwise`
sortedness. -/
theorem mergeWithCost_pairwise {α : Type*} (cmp : α → α → Bool)
    (hTotal : ∀ a b, cmp a b = true ∨ cmp b a = true)
    (hTrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true) :
    ∀ {xs ys : List α},
      xs.Pairwise (fun a b ↦ cmp a b = true) →
      ys.Pairwise (fun a b ↦ cmp a b = true) →
      (mergeWithCost cmp xs ys).1.Pairwise (fun a b ↦ cmp a b = true)
  | [], ys, _, hys => by simpa [mergeWithCost] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeWithCost] using hxs
  | x :: xs, y :: ys, hxs, hys => by
      rw [List.pairwise_cons] at hxs hys
      rcases hxs with ⟨hx, hxs'⟩
      rcases hys with ⟨hy, hys'⟩
      simp only [mergeWithCost]
      split_ifs with hxy
      · rw [List.pairwise_cons]
        refine ⟨?_, mergeWithCost_pairwise cmp hTotal hTrans hxs'
          (List.pairwise_cons.mpr ⟨hy, hys'⟩)⟩
        intro z hz
        have hmem := (mergeWithCost_perm cmp xs (y :: ys)).mem_iff.mp hz
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with hzx | rfl | hzy
        · exact hx z hzx
        · exact hxy
        · exact hTrans x y z hxy (hy z hzy)
      · have hyx : cmp y x = true := by
          rcases hTotal x y with h | h
          · exact (hxy h).elim
          · exact h
        rw [List.pairwise_cons]
        refine ⟨?_, mergeWithCost_pairwise cmp hTotal hTrans
          (List.pairwise_cons.mpr ⟨hx, hxs'⟩) hys'⟩
        intro z hz
        have hmem := (mergeWithCost_perm cmp (x :: xs) ys).mem_iff.mp hz
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with (rfl | hzx) | hzy
        · exact hyx
        · exact hTrans y x z hyx (hx z hzx)
        · exact hy z hzy

/-- Executable top-down merge sort under a Boolean comparator `cmp`, returning the sorted list
together with its total primitive step count (recursive subproblem costs plus linear merge and
list-splitting work). -/
def mergeSortWithCost {α : Type*} (cmp : α → α → Bool) (l : List α) : List α × ℕ :=
  if _ : l.length ≤ 1 then
    (l, l.length)
  else
    let mid := l.length / 2
    let rl := mergeSortWithCost cmp (l.take mid)
    let rr := mergeSortWithCost cmp (l.drop mid)
    let rm := mergeWithCost cmp rl.1 rr.1
    (rm.1, rl.2 + rr.2 + rm.2 + l.length)
termination_by l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- The output list of `mergeSortWithCost` is a permutation of the input list `l`. -/
theorem mergeSortWithCost_perm {α : Type*} (cmp : α → α → Bool) (l : List α) :
    (mergeSortWithCost cmp l).1.Perm l := by
  rw [mergeSortWithCost]
  split_ifs with h
  · exact List.Perm.refl l
  · set mid := l.length / 2
    have hlt₁ : (l.take mid).length < l.length := by simp [List.length_take]; omega
    have hlt₂ : (l.drop mid).length < l.length := by simp [List.length_drop]; omega
    have hp₁ := mergeSortWithCost_perm cmp (l.take mid)
    have hp₂ := mergeSortWithCost_perm cmp (l.drop mid)
    exact (mergeWithCost_perm cmp _ _).trans
      ((hp₁.append hp₂).trans (by rw [List.take_append_drop]))
termination_by l.length

/-- The output list of `mergeSortWithCost` has the same length as the input list `l`. -/
theorem mergeSortWithCost_length {α : Type*} (cmp : α → α → Bool) (l : List α) :
    (mergeSortWithCost cmp l).1.length = l.length :=
  (mergeSortWithCost_perm cmp l).length_eq

/-- Under a total and transitive comparator `cmp`, the output list of `mergeSortWithCost` is
pairwise sorted. -/
theorem mergeSortWithCost_pairwise {α : Type*} (cmp : α → α → Bool)
    (hTotal : ∀ a b, cmp a b = true ∨ cmp b a = true)
    (hTrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true)
    (l : List α) :
    (mergeSortWithCost cmp l).1.Pairwise (fun a b ↦ cmp a b = true) := by
  rw [mergeSortWithCost]
  split_ifs with h
  · match l with
    | [] => exact List.Pairwise.nil
    | [a] => exact List.pairwise_singleton _ a
    | _ :: _ :: _ => simp at h
  · set mid := l.length / 2
    have hlt₁ : (l.take mid).length < l.length := by simp [List.length_take]; omega
    have hlt₂ : (l.drop mid).length < l.length := by simp [List.length_drop]; omega
    exact mergeWithCost_pairwise cmp hTotal hTrans
      (mergeSortWithCost_pairwise cmp hTotal hTrans (l.take mid))
      (mergeSortWithCost_pairwise cmp hTotal hTrans (l.drop mid))
termination_by l.length

/-- Sharp inductive bound on `mergeSortWithCost` steps for nonempty lists: for `l.length = k ≥ 1`,
`(mergeSortWithCost cmp l).2 ≤ 2 * k * Nat.clog 2 k + 2 * k - 1`. -/
private theorem mergeSortWithCost_cost_le_nat_pos {α : Type*} (cmp : α → α → Bool) :
    ∀ k : ℕ, ∀ l : List α, l.length = k → 1 ≤ k →
      (mergeSortWithCost cmp l).2 ≤ 2 * k * Nat.clog 2 k + 2 * k - 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l hlen hk1
    rw [mergeSortWithCost]
    split_ifs with h1
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp [hlen]
    · have hk2 : 2 ≤ k := by omega
      set mid := l.length / 2
      have hlen_l : (l.take mid).length = k / 2 := by
        simp [mid, List.length_take, hlen]
        omega
      have hlen_r : (l.drop mid).length = k - k / 2 := by
        simp [mid, List.length_drop, hlen]
      have h1_lt : k / 2 < k := Nat.div_lt_self (by omega) (by omega)
      have h2_lt : k - k / 2 < k := by omega
      have ihl := ih (k / 2) h1_lt (l.take mid) hlen_l (by omega)
      have ihr := ih (k - k / 2) h2_lt (l.drop mid) hlen_r (by omega)
      have hm := mergeWithCost_cost_le cmp
        (mergeSortWithCost cmp (l.take mid)).1
        (mergeSortWithCost cmp (l.drop mid)).1
      rw [mergeSortWithCost_length, mergeSortWithCost_length, hlen_l, hlen_r] at hm
      have hclog_pos : 1 ≤ Nat.clog 2 k := by
        have hlt : 0 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
        omega
      have hk_le_pow : k ≤ 2 ^ Nat.clog 2 k :=
        (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
      have hpow_split : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        have hsucc : Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 := by omega
        conv_lhs => rw [hsucc, pow_succ]
        ring
      have hclog_l : Nat.clog 2 (k / 2) ≤ Nat.clog 2 k - 1 := by
        rw [Nat.clog_le_iff_le_pow (by omega)]
        omega
      have hclog_r : Nat.clog 2 (k - k / 2) ≤ Nat.clog 2 k - 1 := by
        rw [Nat.clog_le_iff_le_pow (by omega)]
        omega
      have hmul_l : 2 * (k / 2) * Nat.clog 2 (k / 2) ≤ 2 * (k / 2) * (Nat.clog 2 k - 1) :=
        Nat.mul_le_mul_left _ hclog_l
      have hmul_r : 2 * (k - k / 2) * Nat.clog 2 (k - k / 2) ≤
          2 * (k - k / 2) * (Nat.clog 2 k - 1) :=
        Nat.mul_le_mul_left _ hclog_r
      have hdist :
          2 * (k / 2) * (Nat.clog 2 k - 1) + 2 * (k - k / 2) * (Nat.clog 2 k - 1) =
            2 * k * (Nat.clog 2 k - 1) := by
        rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
      have hsub_mul : 2 * k * (Nat.clog 2 k - 1) + 2 * k = 2 * k * Nat.clog 2 k := by
        have hsucc : (Nat.clog 2 k - 1) + 1 = Nat.clog 2 k := by omega
        calc
          2 * k * (Nat.clog 2 k - 1) + 2 * k = 2 * k * ((Nat.clog 2 k - 1) + 1) := by ring
          _ = 2 * k * Nat.clog 2 k := by rw [hsucc]
      dsimp only
      omega

/-- Discrete step-count bound for `mergeSortWithCost`:
`(mergeSortWithCost cmp l).2 ≤ 2 * l.length * Nat.clog 2 l.length + 2 * l.length`. -/
theorem mergeSortWithCost_cost_le_nat {α : Type*} (cmp : α → α → Bool) (l : List α) :
    (mergeSortWithCost cmp l).2 ≤ 2 * l.length * Nat.clog 2 l.length + 2 * l.length := by
  rcases eq_or_ne l.length 0 with h0 | hne
  · rw [mergeSortWithCost]
    split_ifs with h1
    · omega
    · omega
  · have hpos := mergeSortWithCost_cost_le_nat_pos cmp l.length l rfl (by omega)
    omega

/-- Real-valued logarithmic step-count bound for `mergeSortWithCost`:
`((mergeSortWithCost cmp l).2 : ℝ) ≤ 4 * l.length * Real.log l.length + 4 * l.length`. -/
theorem mergeSortWithCost_cost_le_real {α : Type*} (cmp : α → α → Bool) (l : List α) :
    ((mergeSortWithCost cmp l).2 : ℝ) ≤
      4 * (l.length : ℝ) * Real.log (l.length : ℝ) + 4 * (l.length : ℝ) := by
  set n := l.length
  have hnat : ((mergeSortWithCost cmp l).2 : ℝ) ≤
      2 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) := by
    exact_mod_cast mergeSortWithCost_cost_le_nat cmp l
  by_cases hn2 : 2 ≤ n
  · have hclog_pos : 1 ≤ Nat.clog 2 n := by
      have hlt : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega : Nat.clog 2 n - 1 < Nat.clog 2 n)
    have hpow_lt_real : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
      exact_mod_cast hpow_lt
    have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hpow_lt_real
    rw [Real.log_pow] at hlog_lt
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hhalf_le : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * (1 / 2) ≤
        ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
    have hcast_pred : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
      linarith
    have hmul_le : 2 * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
        2 * (n : ℝ) * (2 * Real.log (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hclog_le (by positivity)
    linarith
  · have hn_le : n = 0 ∨ n = 1 := by omega
    rcases hn_le with hn0 | hn1
    · simp only [hn0, Nat.cast_zero, Real.log_zero, mul_zero, zero_mul, add_zero] at hnat ⊢
      exact hnat
    · simp only [hn1, Nat.clog_one_right, Nat.cast_one, Nat.cast_zero, Real.log_one,
        mul_zero, zero_add] at hnat ⊢
      linarith

/-! ### Executable Step-Counted Algorithm 1 and Proposition 1 -/

/-- Executable summation of `f` over a list, returning both the accumulated sum and the exact
number of additions performed. -/
def sumListWithCost {α : Type*} (f : α → ℝ) : List α → ℝ × ℕ
  | [] => (0, 0)
  | a :: as =>
      let r := sumListWithCost f as
      (f a + r.1, r.2 + 1)

/-- The value returned by `sumListWithCost f l` equals `(l.map f).sum`. -/
theorem sumListWithCost_fst {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (sumListWithCost f l).1 = (l.map f).sum
  | [] => by simp [sumListWithCost]
  | a :: as => by simp [sumListWithCost, sumListWithCost_fst f as]

/-- The step count returned by `sumListWithCost f l` equals `l.length`. -/
theorem sumListWithCost_snd {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (sumListWithCost f l).2 = l.length
  | [] => by simp [sumListWithCost]
  | a :: as => by simp [sumListWithCost, sumListWithCost_snd f as]

/-- Auxiliary identity relating the list sum over `s.toList` to the `Finset` sum over `s`. -/
private theorem list_map_sum_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- Step 1 of Algorithm 1: for every outgoing UAV $j \in \{1, \dots, m\}$, traverse its incident
flow list $\Lambda_j$ to compute $H_j = \sum_{i \in \Lambda_j} T_i$, charging one loop-overhead
step per UAV plus one arithmetic step per incident flow. -/
noncomputable def alg1Step1Exec {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) : (Fin m → ℝ) × ℕ :=
  (fun j ↦ (sumListWithCost T (uavFlows passesThrough j).toList).1,
    ∑ j : Fin m, ((sumListWithCost T (uavFlows passesThrough j).toList).2 + 1))

/-- Step 1 of Algorithm 1 computes the exact vector of UAV replacement times $H_j$. -/
theorem alg1Step1Exec_fst {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) :
    (alg1Step1Exec passesThrough T).1 = uavReplacementTime passesThrough T := by
  funext j
  dsimp only [alg1Step1Exec]
  rw [sumListWithCost_fst, list_map_sum_toList, uavReplacementTime_def]

/-- Exact step count of Step 1 of Algorithm 1: $m + \sum_{j=1}^m |\Lambda_j|$. -/
theorem alg1Step1Exec_snd {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) :
    (alg1Step1Exec passesThrough T).2 = m + ∑ j : Fin m, (uavFlows passesThrough j).card := by
  simp only [alg1Step1Exec, sumListWithCost_snd, Finset.length_toList, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

/-- Step 2 of Algorithm 1: using the computed vector $H = (\mathrm{alg1Step1Exec}).1$, for every
flow $i \in \{1, \dots, n\}$, traverse its incident UAV list $\Delta_i$ to compute
$S_i = \sum_{j \in \Delta_i} P_j / H_j$, charging one loop-overhead step per flow plus one
arithmetic step per incident UAV. -/
noncomputable def alg1Step2Exec {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) : (Fin n → ℝ) × ℕ :=
  let H := (alg1Step1Exec passesThrough T).1
  (fun i ↦ (sumListWithCost (fun j ↦ P j / H j) (flowUAVs passesThrough i).toList).1,
    ∑ i : Fin n,
      ((sumListWithCost (fun j ↦ P j / H j) (flowUAVs passesThrough i).toList).2 + 1))

/-- Step 2 of Algorithm 1 computes the exact vector of flow priority scores $S_i$. -/
theorem alg1Step2Exec_fst {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (alg1Step2Exec passesThrough T P).1 = flowScore passesThrough T P := by
  funext i
  dsimp only [alg1Step2Exec]
  rw [alg1Step1Exec_fst, sumListWithCost_fst, list_map_sum_toList, flowScore_def]

/-- Exact step count of Step 2 of Algorithm 1: $n + \sum_{i=1}^n |\Delta_i|$. -/
theorem alg1Step2Exec_snd {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (alg1Step2Exec passesThrough T P).2 = n + ∑ i : Fin n, (flowUAVs passesThrough i).card := by
  simp only [alg1Step2Exec, sumListWithCost_snd, Finset.length_toList, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

/-- Step 3 of Algorithm 1: sort all $n$ flow indices `List.finRange n` in descending order of the
computed scores $S = (\mathrm{alg1Step2Exec}).1$ using `mergeSortWithCost`. -/
noncomputable def alg1Step3Exec {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) : List (Fin n) × ℕ :=
  let S := (alg1Step2Exec passesThrough T P).1
  mergeSortWithCost (fun i₁ i₂ ↦ @decide (S i₂ ≤ S i₁) (Classical.dec _)) (List.finRange n)

/-- The sorted list returned by Step 3 of Algorithm 1 is a permutation of `List.finRange n`. -/
theorem alg1Step3Exec_perm {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (alg1Step3Exec passesThrough T P).1.Perm (List.finRange n) :=
  mergeSortWithCost_perm _ (List.finRange n)

/-- The sorted list returned by Step 3 of Algorithm 1 has length `n`. -/
theorem alg1Step3Exec_length {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (alg1Step3Exec passesThrough T P).1.length = n := by
  rw [(alg1Step3Exec_perm passesThrough T P).length_eq, List.length_finRange]

/-- The handover permutation $\sigma \in S_n$ constructed directly from the sorted flow list
produced by Step 3 of Algorithm 1. -/
noncomputable def alg1ExecSchedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) : Equiv.Perm (Fin n) :=
  let l := (alg1Step3Exec passesThrough T P).1
  have hlen : l.length = n := alg1Step3Exec_length passesThrough T P
  have hnodup : l.Nodup :=
    (alg1Step3Exec_perm passesThrough T P).nodup_iff.mpr (List.nodup_finRange n)
  let f : Fin n → Fin n := fun k ↦ l[k.val]'(by omega)
  have hInj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval : k₁.val = k₂.val := (hnodup.getElem_inj_iff).mp heq
    exact Fin.ext hval
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hInj)

/-- Functional correctness of the executable Algorithm 1 implementation: the schedule
`alg1ExecSchedule` produced by Steps 1–3 satisfies `IsAlgorithm1Schedule` (handing over flows in
non-increasing order of their scores $S_i$). -/
theorem isAlgorithm1Schedule_alg1ExecSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (T : Fin n → ℝ) (P : Fin m → ℝ) :
    IsAlgorithm1Schedule passesThrough T P (alg1ExecSchedule passesThrough T P) := by
  intro k₁ k₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · set S := (alg1Step2Exec passesThrough T P).1
    let cmp : Fin n → Fin n → Bool :=
      fun i₁ i₂ ↦ @decide (S i₂ ≤ S i₁) (Classical.dec _)
    have hTotal : ∀ a b, cmp a b = true ∨ cmp b a = true := by
      intro a b
      rcases le_total (S b) (S a) with h | h
      · exact Or.inl (decide_eq_true_eq.mpr h)
      · exact Or.inr (decide_eq_true_eq.mpr h)
    have hTrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      intro a b c hab hbc
      exact decide_eq_true_eq.mpr
        (le_trans (decide_eq_true_eq.mp hbc) (decide_eq_true_eq.mp hab))
    have hPair : (alg1Step3Exec passesThrough T P).1.Pairwise (fun a b ↦ cmp a b = true) :=
      mergeSortWithCost_pairwise cmp hTotal hTrans (List.finRange n)
    have hlen : (alg1Step3Exec passesThrough T P).1.length = n :=
      alg1Step3Exec_length passesThrough T P
    have hcmp : cmp ((alg1Step3Exec passesThrough T P).1[k₁.val]'(by omega))
        ((alg1Step3Exec passesThrough T P).1[k₂.val]'(by omega)) = true :=
      (List.pairwise_iff_getElem.mp hPair) k₁.val k₂.val (by omega) (by omega) hlt
    have hSle : S ((alg1Step3Exec passesThrough T P).1[k₂.val]'(by omega)) ≤
        S ((alg1Step3Exec passesThrough T P).1[k₁.val]'(by omega)) :=
      decide_eq_true_eq.mp hcmp
    have hSeq : S = flowScore passesThrough T P := alg1Step2Exec_fst passesThrough T P
    rw [hSeq] at hSle
    simpa [alg1ExecSchedule] using hSle

/-- Total primitive step count of executing all four steps of Algorithm 1:
Step 1 (computing $H_j$), Step 2 (computing $S_i$), Step 3 (merge-sorting the $n$ scores), and
Step 4 (emitting the $n$ handovers in the sorted order). -/
noncomputable def alg1ExecSteps {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) : ℕ :=
  (alg1Step1Exec passesThrough T).2 + (alg1Step2Exec passesThrough T P).2 +
    (alg1Step3Exec passesThrough T P).2 + n

/-- Unfolding lemma for `alg1ExecSteps`. -/
theorem alg1ExecSteps_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    alg1ExecSteps passesThrough T P =
      (alg1Step1Exec passesThrough T).2 + (alg1Step2Exec passesThrough T P).2 +
        (alg1Step3Exec passesThrough T P).2 + n := by
  rfl

/-- Operation count of Step 1 of the heuristic algorithm (computing
$H_j = \sum_{i \in \Lambda_j} T_i$ for $1 \le j \le m$): $\sum_{j=1}^m |\Lambda_j|$. -/
@[expose] def alg1Step1Ops {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] : ℕ :=
  ∑ j : Fin m, (uavFlows passesThrough j).card

/-- Operation count of Step 2 of the heuristic algorithm (computing
$S_i = \sum_{j \in \Delta_i} P_j / H_j$ for $1 \le i \le n$): $\sum_{i=1}^n |\Delta_i|$. -/
@[expose] def alg1Step2Ops {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] : ℕ :=
  ∑ i : Fin n, (flowUAVs passesThrough i).card

/-- Discrete comparison-sort operation count of Step 3 of the heuristic algorithm (sorting $n$ flow
scores $S_i$): $n \lceil \log_2 n \rceil$. -/
@[expose] def alg1Step3Ops (n : ℕ) : ℕ :=
  n * Nat.clog 2 n

/-- Unfolding lemma for `alg1Step1Ops`. -/
theorem alg1Step1Ops_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1Step1Ops passesThrough = ∑ j : Fin m, (uavFlows passesThrough j).card := by
  rfl

/-- Unfolding lemma for `alg1Step2Ops`. -/
theorem alg1Step2Ops_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1Step2Ops passesThrough = ∑ i : Fin n, (flowUAVs passesThrough i).card := by
  rfl

/-- Unfolding lemma for `alg1Step3Ops`. -/
theorem alg1Step3Ops_def (n : ℕ) : alg1Step3Ops n = n * Nat.clog 2 n := by
  rfl

/-- Step 1 and Step 2 of the heuristic algorithm process the exact same number of flow-UAV
incidences: $\sum_{j=1}^m |\Lambda_j| = \sum_{i=1}^n |\Delta_i|$. -/
theorem alg1Step1Ops_eq_alg1Step2Ops {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1Step1Ops passesThrough = alg1Step2Ops passesThrough :=
  (sum_card_flowUAVs_eq_sum_card_uavFlows passesThrough).symm

/-- Worst-case upper bound on Step 1 operations: $\sum_{j=1}^m |\Lambda_j| \le n m$. -/
theorem alg1Step1Ops_le_mul {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1Step1Ops passesThrough ≤ n * m :=
  sum_card_uavFlows_le_mul passesThrough

/-- Worst-case upper bound on Step 2 operations: $\sum_{i=1}^n |\Delta_i| \le n m$. -/
theorem alg1Step2Ops_le_mul {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1Step2Ops passesThrough ≤ n * m :=
  sum_card_flowUAVs_le_mul passesThrough

/-- Overall asymptotic complexity bound of the heuristic algorithm:
$n \log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|$. -/
noncomputable def alg1ComplexityBound {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] : ℝ :=
  (n : ℝ) * Real.log (n : ℝ) +
    (∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ)) +
    (∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ))

/-- Unfolding lemma for `alg1ComplexityBound`. -/
theorem alg1ComplexityBound_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1ComplexityBound passesThrough =
      (n : ℝ) * Real.log (n : ℝ) +
        (∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ)) +
        (∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ)) := by
  rfl

/-- Decomposition of `alg1ComplexityBound` into the three steps of the heuristic algorithm. -/
theorem alg1ComplexityBound_eq_steps {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1ComplexityBound passesThrough =
      (n : ℝ) * Real.log (n : ℝ) +
        (alg1Step2Ops passesThrough : ℝ) +
        (alg1Step1Ops passesThrough : ℝ) := by
  rw [alg1ComplexityBound_def, alg1Step1Ops_def, alg1Step2Ops_def]
  push_cast
  rfl

/-- By bipartite double counting, the overall complexity bound simplifies to
$n \log(n) + 2 \sum_{i=1}^n |\Delta_i|$. -/
theorem alg1ComplexityBound_eq_two_mul_incidences {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough] :
    alg1ComplexityBound passesThrough =
      (n : ℝ) * Real.log (n : ℝ) +
        2 * (∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ)) := by
  rw [alg1ComplexityBound_eq_steps, alg1Step1Ops_eq_alg1Step2Ops, alg1Step2Ops_def]
  push_cast
  ring

/-- For every natural number `n`, `(n : ℝ) * Real.log (n : ℝ)` is nonnegative. -/
private theorem natCast_mul_log_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact mul_nonneg (by positivity) (Real.log_nonneg hn1)

/-- Nonnegativity of `alg1ComplexityBound`. -/
theorem alg1ComplexityBound_nonneg {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    0 ≤ alg1ComplexityBound passesThrough := by
  rw [alg1ComplexityBound_def]
  have h1 := natCast_mul_log_nonneg n
  have h2 : 0 ≤ ∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have h3 : 0 ≤ ∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  linarith

/-- Worst-case density upper bound on `alg1ComplexityBound`:
$\mathrm{alg1ComplexityBound} \le n \log(n) + 2 n m$. -/
theorem alg1ComplexityBound_le_nm {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] :
    alg1ComplexityBound passesThrough ≤
      (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) * (m : ℝ) := by
  rw [alg1ComplexityBound_eq_two_mul_incidences]
  have hCard :
      (∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ)) ≤ (n : ℝ) * (m : ℝ) := by
    exact_mod_cast sum_card_flowUAVs_le_mul passesThrough
  linarith

/-- General step-count upper bound for executable Algorithm 1 without nonemptiness assumptions:
the total step count is at most
$4 n \log(n) + 6 n + m + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|$. -/
theorem alg1ExecSteps_le_general {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (alg1ExecSteps passesThrough T P : ℝ) ≤
      4 * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) + (m : ℝ) +
        (∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ)) +
        (∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ)) := by
  rw [alg1ExecSteps_def, alg1Step1Exec_snd, alg1Step2Exec_snd]
  have hstep3 : ((alg1Step3Exec passesThrough T P).2 : ℝ) ≤
      4 * (n : ℝ) * Real.log (n : ℝ) + 4 * (n : ℝ) := by
    have h := mergeSortWithCost_cost_le_real
      (fun i₁ i₂ ↦ @decide ((alg1Step2Exec passesThrough T P).1 i₂ ≤
        (alg1Step2Exec passesThrough T P).1 i₁) (Classical.dec _))
      (List.finRange n)
    simpa [alg1Step3Exec, List.length_finRange] using h
  push_cast
  linarith

/-- Proposition 1 (explicit universal constant): whenever every flow traverses at least one
outgoing UAV and every outgoing UAV is traversed by at least one flow, the total step count of
executable Algorithm 1 is bounded by $7 \cdot \mathrm{alg1ComplexityBound}$. -/
theorem alg1ExecSteps_le_seven_mul_bound {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (hFlow : ∀ i : Fin n, (flowUAVs passesThrough i).Nonempty)
    (hUAV : ∀ j : Fin m, (uavFlows passesThrough j).Nonempty) :
    (alg1ExecSteps passesThrough T P : ℝ) ≤ 7 * alg1ComplexityBound passesThrough := by
  have hgen := alg1ExecSteps_le_general passesThrough T P
  have hn_le : (n : ℝ) ≤ ∑ i : Fin n, ((flowUAVs passesThrough i).card : ℝ) := by
    exact_mod_cast card_le_sum_card_flowUAVs passesThrough hFlow
  have hm_le : (m : ℝ) ≤ ∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ) := by
    exact_mod_cast card_le_sum_card_uavFlows passesThrough hUAV
  have hlog_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := natCast_mul_log_nonneg n
  have huav_nonneg : 0 ≤ ∑ j : Fin m, ((uavFlows passesThrough j).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  rw [alg1ComplexityBound_def]
  linarith

/-- Proposition 1 (`Asymptotics.IsBigO` formulation): over all non-degenerate problem instances
`(n, m, passesThrough, T, P)` in which every flow traverses at least one outgoing UAV and every
outgoing UAV is traversed by at least one flow, the step count of executable Algorithm 1 is
$\mathcal{O}\left(n\log(n) + \sum_{i=1}^n |\Delta_i| + \sum_{j=1}^m |\Lambda_j|\right)$. -/
theorem proposition_1_alg1_isBigO :
    Asymptotics.IsBigO
      (⊤ : Filter
        { x : Σ (n : ℕ) (m : ℕ),
            (Fin n → Fin m → Bool) × (Fin n → ℝ) × (Fin m → ℝ) //
          (∀ i : Fin x.1,
            (flowUAVs (fun i j ↦ x.2.2.1 i j = true) i).Nonempty) ∧
          (∀ j : Fin x.2.1,
            (uavFlows (fun i j ↦ x.2.2.1 i j = true) j).Nonempty) })
      (fun x ↦
        (alg1ExecSteps (fun i j ↦ x.1.2.2.1 i j = true)
          x.1.2.2.2.1 x.1.2.2.2.2 : ℝ))
      (fun x ↦ alg1ComplexityBound (fun i j ↦ x.1.2.2.1 i j = true)) := by
  refine Asymptotics.IsBigO.of_bound 7 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (alg1ComplexityBound_nonneg _)]
  exact alg1ExecSteps_le_seven_mul_bound (fun i j ↦ x.1.2.2.1 i j = true)
    x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2

end Papers.arxiv_2504_07500
