module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Hemmati, Yonas Ayalew, Ahmad
   Mohammadi, Reza Ahmari, Parham Kebria, Abdollah Homaifar, Mehrdad Saif, "Conflict-Free Flight
   Scheduling Using Strategic Demand Capacity Balancing for Urban Air Mobility Operations",
   arXiv:2511.11854 (v1), https://arxiv.org/abs/2511.11854v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11854.PairwiseConflictAvoidance

/-!
# Multi-Agent Conflict-Free Flight Scheduling

This module formalizes multi-agent conflict-free flight scheduling, delay and residual performance
metrics, global delay minimization on a compact departure horizon, and greedy sequential Pairwise
Conflict Avoidance (PCA) interval elimination under standard Lean axioms.

For $N$ constant-velocity flights $\vec{F}_0, \dots, \vec{F}_{N-1}$ with departure schedule
$T : \mathrm{Fin}\ N \to \mathbb{R}$, flight $i$ has elapsed flight time $\tau - T_i$ at global
clock time $\tau$, and the schedule is conflict-free at buffer $h$ (`IsMultiAgentConflictFree`)
iff every distinct pair $(i, j)$ satisfies `IsPairwiseConflictFree (F i) (F j) h (T j - T i)`.
Sequential PCA elimination (`pcaMultiAgentSchedule`) repeatedly selects the infimum of the
per-agent horizon obtained by removing shifted open conflict intervals of already scheduled
flights, guaranteeing conflict-free schedules whenever `sufficientHorizon F h ≤ tFinal`.

## Main declarations

* `Papers.arxiv_2511_11854.IsMultiAgentConflictFree`,
  `Papers.arxiv_2511_11854.isMultiAgentConflictFree_iff_pairwise`,
  `Papers.arxiv_2511_11854.isMultiAgentConflictFree_iff_lt`: multi-agent buffer separation across
  all global clock times and equivalence with pairwise PCA separation at delay differences.
* `Papers.arxiv_2511_11854.PrintedEq008Condition`,
  `Papers.arxiv_2511_11854.not_isMultiAgentConflictFree_errataSchedule_colliding`,
  `Papers.arxiv_2511_11854.printedEq008Condition_errataSchedule_colliding`,
  `Papers.arxiv_2511_11854.isMultiAgentConflictFree_errataSchedule_safe`: intended-domain
  counterexample witnessing the sign discrepancy between printed and elapsed-time multi-agent
  separation conditions.
* `Papers.arxiv_2511_11854.totalDelay`, `Papers.arxiv_2511_11854.averageDelay`,
  `Papers.arxiv_2511_11854.sumSquaredResiduals`, `Papers.arxiv_2511_11854.feasibleSchedules`,
  `Papers.arxiv_2511_11854.isCompact_feasibleSchedules`,
  `Papers.arxiv_2511_11854.exists_isLeast_totalDelay_feasibleSchedules`,
  `Papers.arxiv_2511_11854.exists_isLeast_averageDelay_feasibleSchedules`,
  `Papers.arxiv_2511_11854.exists_eq_zero_of_isLeast_totalDelay_feasibleSchedules`: delay metrics,
  SSR, compactness of the constrained feasible schedule set, existence of global minimizers, and
  zero-departure anchoring of every global delay minimizer.
* `Papers.arxiv_2511_11854.shiftedConflictInterval`,
  `Papers.arxiv_2511_11854.agentFeasibleHorizon`,
  `Papers.arxiv_2511_11854.pcaMultiAgentSchedule`, `Papers.arxiv_2511_11854.sufficientHorizon`,
  `Papers.arxiv_2511_11854.pcaMultiAgentSchedule_mem_feasibleSchedules`,
  `Papers.arxiv_2511_11854.isLeast_pcaMultiAgentSchedule_step`,
  `Papers.arxiv_2511_11854.pcaMultiAgentSchedule_eq_zero_or_tangential`: sequential PCA
  algorithm, boundary/tangential structure of the infimum, sufficient horizon bound, feasibility,
  stepwise optimality, and tangential buffer passage.
* `Papers.arxiv_2511_11854.persistentHorizon`, `Papers.arxiv_2511_11854.printedAlg1Schedule`,
  `Papers.arxiv_2511_11854.errata3Flights`,
  `Papers.arxiv_2511_11854.errata3Flights_intended_domain`,
  `Papers.arxiv_2511_11854.errata3Flights_scheduled_arrivals_le_thirty`,
  `Papers.arxiv_2511_11854.pcaMultiAgentSchedule_errata3Flights_two`,
  `Papers.arxiv_2511_11854.pcaMultiAgentSchedule_errata3Flights_mem_feasibleSchedules`,
  `Papers.arxiv_2511_11854.persistentHorizon_errata3Flights_two_eq_empty`,
  `Papers.arxiv_2511_11854.persistentHorizon_errata3Flights_two_gt_thirtyFour`,
  `Papers.arxiv_2511_11854.persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq_empty`,
  `Papers.arxiv_2511_11854.printedAlg1Schedule_errata3Flights_two_gt_thirtyFour`, and
  Papers.arxiv_2511_11854.totalDelay_pcaMultiAgentSchedule_add_thirtyFour_lt_printedAlg1Schedule:
  three-flight intended-domain witness contrasting per-agent horizon resets against the literal
  un-reset Algorithm 1 recursion at $t_{\mathrm{final}} = 30$ and all $t_{\mathrm{final}} \ge 36$.

## Source correspondence

All declarations correspond to `arXiv:2511.11854v1` (`root.tex`):
* Section III.B, Equation (8) (`\label{eqn:eq008}`, lines 253–264, 277): `IsMultiAgentConflictFree`,
  `isMultiAgentConflictFree_iff_pairwise`, `isMultiAgentConflictFree_two_zero_iff`,
  `PrintedEq008Condition`, `feasibleSchedules`, `exists_isLeast_totalDelay_feasibleSchedules`,
  `exists_isLeast_averageDelay_feasibleSchedules`,
  `exists_eq_zero_of_isLeast_totalDelay_feasibleSchedules`.
* Section III.B, Algorithm 1 (`\label{algorithm:1}`, lines 274–300): `shiftedConflictInterval`,
  `agentFeasibleHorizon`, `isCompact_agentFeasibleHorizon`,
  `csInf_agentFeasibleHorizon_eq_zero_or_exists_upper`, `pcaMultiAgentSchedule`,
  `sufficientHorizon`, `pcaMultiAgentSchedule_mem_feasibleSchedules`,
  `isLeast_pcaMultiAgentSchedule_step`, `pcaMultiAgentSchedule_eq_zero_or_tangential`,
  `persistentHorizon`, `printedAlg1Schedule`, `errata3Flights`,
  `errata3Flights_scheduled_arrivals_le_thirty`, `persistentHorizon_errata3Flights_two_eq_empty`,
  `persistentHorizon_errata3Flights_two_gt_thirtyFour`,
  `persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq_empty`,
  `printedAlg1Schedule_errata3Flights_two_gt_thirtyFour`,
  `totalDelay_pcaMultiAgentSchedule_add_thirtyFour_lt_printedAlg1Schedule`.
* Section III.C, Equation (9) (`\label{eqn:eq009}`, lines 305–318) and Section IV.A, Table I
  (`\label{table01}`, lines 385–405): `totalDelay`, `averageDelay`, `averageDelay_nonneg`,
  `averageDelay_le_averageDelay_iff`, `sumSquaredResiduals`.

## Formalization Notes

In `arXiv:2511.11854v1`, two discrepancies occur in Section III.B:
1. Printed Equation (8) (`\label{eqn:eq008}`, lines 258 and 262) writes
   $|\vec{P}_{F_i}(t + t_i^d) - \vec{P}_{F_j}(t + t_j^d)| \ge h$ with $+t_i^d$ rather than the
   elapsed-time arguments $\tau - t_i^d$ matching Equation (1). On `![errataFlightA, errataFlightB]`
   with `errataBufferH = 3 / 2`, the colliding schedule `![0, 9 / 2]` satisfies
   `PrintedEq008Condition` (`printedEq008Condition_errataSchedule_colliding`) while colliding at
   clock time $\tau = 25 / 2$ (`not_isMultiAgentConflictFree_errataSchedule_colliding`), whereas the
   safe schedule `![9 / 2, 0]` satisfies `IsMultiAgentConflictFree` while violating
   `PrintedEq008Condition`.
2. Printed Algorithm 1 (`\label{algorithm:1}`, lines 289–296) initializes the candidate horizon
   $H \leftarrow [0, t_{\mathrm{final}}]$ outside the outer `for agent_j` loop rather than resetting
   $H$ per agent turn as described in lines 275–276 and illustrated by Table IV. On `errata3Flights`
   at mission-completion horizon $t_{\mathrm{final}} = 30$ (where all three scheduled arrivals
   satisfy $T_i + d_i \le 30$, `errata3Flights_scheduled_arrivals_le_thirty`) and buffer
   $h = 3 / 2$, `pcaMultiAgentSchedule` yields a conflict-free feasible schedule with $T_2 = 0$
   (`pcaMultiAgentSchedule_errata3Flights_mem_feasibleSchedules`), whereas the literal un-reset
   recursion `printedAlg1Schedule` encounters an empty `persistentHorizon` at the third agent
   (`persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq_empty`,
   `persistentHorizon_errata3Flights_two_eq_empty`), excludes $[0, 34]$ for every
   $t_{\mathrm{final}} \ge 30$ (`persistentHorizon_errata3Flights_two_gt_thirtyFour`), and for every
   overestimated horizon $t_{\mathrm{final}} \ge 36$ assigns $T_2 > 34$
   (`printedAlg1Schedule_errata3Flights_two_gt_thirtyFour`), incurring more than $34$ seconds of
   unnecessary extra total delay
   (`totalDelay_pcaMultiAgentSchedule_add_thirtyFour_lt_printedAlg1Schedule`).
-/

public section

namespace Papers.arxiv_2511_11854

open scoped InnerProductSpace

/-! ### Multi-Agent Conflict-Free Schedules, Repaired Objective, and Sign Erratum -/

section MultiAgentNormed

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- Multi-agent conflict-free predicate: for every distinct pair of flights $(i, j)$ and every
global clock time $\tau \in \mathbb{R}$, the positions evaluated at elapsed flight times
$\tau - T_i$ and $\tau - T_j$ maintain separation at least $h$. -/
def IsMultiAgentConflictFree {N : ℕ} (F : Fin N → Flight E) (h : ℝ) (T : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ τ : ℝ, h ≤ ‖(F i).position (τ - T i) - (F j).position (τ - T j)‖

/-- Unfolding characterization for `IsMultiAgentConflictFree`. -/
@[simp, grind =]
theorem isMultiAgentConflictFree_iff {N : ℕ} (F : Fin N → Flight E) (h : ℝ) (T : Fin N → ℝ) :
    IsMultiAgentConflictFree F h T ↔
      ∀ i j : Fin N, i ≠ j → ∀ τ : ℝ,
        h ≤ ‖(F i).position (τ - T i) - (F j).position (τ - T j)‖ := by rfl

/-- Multi-agent conflict avoidance holds iff every distinct ordered pair $(i, j)$ is pairwise
conflict-free at relative departure delay $T_j - T_i$. -/
theorem isMultiAgentConflictFree_iff_pairwise {N : ℕ} (F : Fin N → Flight E) (h : ℝ)
    (T : Fin N → ℝ) :
    IsMultiAgentConflictFree F h T ↔
      ∀ i j : Fin N, i ≠ j → IsPairwiseConflictFree (F i) (F j) h (T j - T i) := by
  rw [isMultiAgentConflictFree_iff]
  refine ⟨fun hcf i j hij ↦ ?_, fun hcf i j hij τ ↦ ?_⟩
  · rw [show T j - T i = -T i - -T j by ring, isPairwiseConflictFree_sub_iff]
    intro t; simpa [sub_eq_add_neg] using hcf i j hij (t + -T j + T j)
  · have hp := (isPairwiseConflictFree_sub_iff (F i) (F j) h (-T i) (-T j)).mp
      (by simpa [sub_eq_add_neg, add_comm] using hcf i j hij)
    simpa [sub_eq_add_neg] using hp τ

/-- By reversal symmetry, `IsMultiAgentConflictFree` reduces to checking pairs `i < j`. -/
theorem isMultiAgentConflictFree_iff_lt {N : ℕ} (F : Fin N → Flight E) (h : ℝ) (T : Fin N → ℝ) :
    IsMultiAgentConflictFree F h T ↔
      ∀ i j : Fin N, i < j → IsPairwiseConflictFree (F i) (F j) h (T j - T i) := by
  rw [isMultiAgentConflictFree_iff_pairwise]
  refine ⟨fun hcf i j hij ↦ hcf i j hij.ne, fun hcf i j hij ↦ ?_⟩
  rcases hij.lt_or_gt with hlt | hgt
  · exact hcf i j hlt
  · rw [show T j - T i = -(T i - T j) by ring, ← isPairwiseConflictFree_swap_iff_neg]
    exact hcf j i hgt

/-- Consistency of the two-agent schedule `![0, td]` with `IsPairwiseConflictFree`. -/
theorem isMultiAgentConflictFree_two_zero_iff (fA fB : Flight E) (h td : ℝ) :
    IsMultiAgentConflictFree ![fA, fB] h ![0, td] ↔ IsPairwiseConflictFree fA fB h td := by
  rw [isMultiAgentConflictFree_iff_lt]
  refine ⟨fun hcf ↦ by simpa using hcf 0 1 (by decide), fun hcf i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simpa using hcf

/-- Uniform time shifts preserve multi-agent conflict avoidance. -/
theorem isMultiAgentConflictFree_add_const {N : ℕ} (F : Fin N → Flight E) (h c : ℝ)
    (T : Fin N → ℝ) :
    IsMultiAgentConflictFree F h (fun i ↦ T i + c) ↔ IsMultiAgentConflictFree F h T := by
  simp only [isMultiAgentConflictFree_iff_pairwise, add_sub_add_right_eq_sub]

/-- Literally translated condition with `+T_i` and `+T_j` in place of elapsed flight times. -/
def PrintedEq008Condition {N : ℕ} (F : Fin N → Flight E) (h : ℝ) (T : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ t : ℝ, h ≤ ‖(F i).position (t + T i) - (F j).position (t + T j)‖

/-- Unfolding characterization for `PrintedEq008Condition`. -/
@[simp, grind =]
theorem printedEq008Condition_iff {N : ℕ} (F : Fin N → Flight E) (h : ℝ) (T : Fin N → ℝ) :
    PrintedEq008Condition F h T ↔
      ∀ i j : Fin N, i ≠ j → ∀ t : ℝ,
        h ≤ ‖(F i).position (t + T i) - (F j).position (t + T j)‖ := by rfl

/-- `PrintedEq008Condition` holds iff every distinct ordered pair satisfies pairwise conflict
avoidance at the reversed difference `T i - T j`. -/
theorem printedEq008Condition_iff_pairwise {N : ℕ} (F : Fin N → Flight E) (h : ℝ)
    (T : Fin N → ℝ) :
    PrintedEq008Condition F h T ↔
      ∀ i j : Fin N, i ≠ j → IsPairwiseConflictFree (F i) (F j) h (T i - T j) := by
  rw [printedEq008Condition_iff]
  exact ⟨fun hp i j hij ↦ (isPairwiseConflictFree_sub_iff (F i) (F j) h (T i) (T j)).mpr
      (hp i j hij),
    fun hp i j hij ↦ (isPairwiseConflictFree_sub_iff (F i) (F j) h (T i) (T j)).mp (hp i j hij)⟩

end MultiAgentNormed

/-- Under the colliding benchmark schedule `![0, 9 / 2]`, both flights coincide at `(10, 10)` at
global clock time `τ = 25 / 2`. -/
theorem errataSchedule_colliding_at_clock :
    (![errataFlightA, errataFlightB] (0 : Fin 2)).position (25 / 2 - ![0, 9 / 2] (0 : Fin 2)) =
      vec2 10 10 ∧
      (![errataFlightA, errataFlightB] (1 : Fin 2)).position
        (25 / 2 - ![0, 9 / 2] (1 : Fin 2)) = vec2 10 10 := by
  have ht0 : (25 / 2 : ℝ) - ![0, 9 / 2] (0 : Fin 2) = 25 / 2 := by simp
  have ht1 : (25 / 2 : ℝ) - ![0, 9 / 2] (1 : Fin 2) = 8 := by norm_num
  change errataFlightA.position (25 / 2 - ![0, 9 / 2] (0 : Fin 2)) = vec2 10 10 ∧
    errataFlightB.position (25 / 2 - ![0, 9 / 2] (1 : Fin 2)) = vec2 10 10
  rw [ht0, ht1]; exact errataFlights_nominal_intersection

/-- The benchmark schedule `![0, 9 / 2]` violates `IsMultiAgentConflictFree` at buffer `3 / 2`. -/
theorem not_isMultiAgentConflictFree_errataSchedule_colliding :
    ¬ IsMultiAgentConflictFree ![errataFlightA, errataFlightB] errataBufferH ![0, 9 / 2] := by
  rw [isMultiAgentConflictFree_two_zero_iff]
  exact not_isPairwiseConflictFree_errataFlights_collision

private theorem isPairwiseConflictFree_errataFlights_neg :
    IsPairwiseConflictFree errataFlightA errataFlightB errataBufferH (-(9 / 2)) := by
  have hCross : cross2D errataFlightA.velocity errataFlightB.velocity ≠ 0 := by
    rw [errataFlightA_def, errataFlightB_def, cross2D_vec2]; norm_num
  rw [isPairwiseConflictFree_iff_notMem_pcaConflictInterval hCross
    (by rw [errataBufferH_def]; norm_num), mem_pcaConflictInterval_iff]
  intro ⟨hlt, _⟩; linarith [pcaRootLower_errataFlights_pos]

/-- The colliding schedule `![0, 9 / 2]` nevertheless satisfies `PrintedEq008Condition`. -/
theorem printedEq008Condition_errataSchedule_colliding :
    PrintedEq008Condition ![errataFlightA, errataFlightB] errataBufferH ![0, 9 / 2] := by
  rw [printedEq008Condition_iff_pairwise]; intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa [show (0 : ℝ) - 9 / 2 = -(9 / 2) by ring] using isPairwiseConflictFree_errataFlights_neg
  · change IsPairwiseConflictFree errataFlightB errataFlightA errataBufferH (9 / 2 - 0)
    rw [show (9 / 2 : ℝ) - 0 = -(-(9 / 2)) by ring, ← isPairwiseConflictFree_swap_iff_neg]
    exact isPairwiseConflictFree_errataFlights_neg
  · exact absurd rfl hij

/-- The reversed schedule `![9 / 2, 0]` satisfies `IsMultiAgentConflictFree` at buffer `3 / 2`. -/
theorem isMultiAgentConflictFree_errataSchedule_safe :
    IsMultiAgentConflictFree ![errataFlightA, errataFlightB] errataBufferH ![9 / 2, 0] := by
  rw [isMultiAgentConflictFree_iff_lt]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    simpa [show (0 : ℝ) - 9 / 2 = -(9 / 2) by ring] using isPairwiseConflictFree_errataFlights_neg

/-- The safe schedule `![9 / 2, 0]` violates `PrintedEq008Condition`. -/
theorem not_printedEq008Condition_errataSchedule_safe :
    ¬ PrintedEq008Condition ![errataFlightA, errataFlightB] errataBufferH ![9 / 2, 0] := by
  rw [printedEq008Condition_iff_pairwise]; intro hp
  have h01 := hp 0 1 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h01
  exact not_isPairwiseConflictFree_errataFlights_collision h01

/-! ### Performance Metrics and Compact Constrained Optimization -/

/-- Total system departure delay $\sum_{i} T_i$. -/
def totalDelay {N : ℕ} (T : Fin N → ℝ) : ℝ := ∑ i : Fin N, T i

/-- Unfolding characterization for `totalDelay`. -/
theorem totalDelay_def {N : ℕ} (T : Fin N → ℝ) : totalDelay T = ∑ i : Fin N, T i := by rfl

/-- Total delay is nonnegative when all departure delays are nonnegative. -/
theorem totalDelay_nonneg {N : ℕ} {T : Fin N → ℝ} (hT : ∀ i, 0 ≤ T i) : 0 ≤ totalDelay T := by
  rw [totalDelay_def]; exact Finset.sum_nonneg fun i _ ↦ hT i

/-- `totalDelay` is continuous on the product topology of `Fin N → ℝ`. -/
theorem continuous_totalDelay {N : ℕ} : Continuous (totalDelay (N := N)) := by
  have hfun : (totalDelay (N := N)) = fun T ↦ ∑ i : Fin N, T i := funext totalDelay_def
  rw [hfun]
  have hsum : ∀ s : Finset (Fin N), Continuous (fun T : Fin N → ℝ ↦ ∑ i ∈ s, T i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | cons a s _ ih => simp only [Finset.sum_cons]; exact (continuous_apply a).add ih
  exact hsum Finset.univ

/-- Average departure delay $\frac{1}{N} \sum_{i} T_i$. -/
noncomputable def averageDelay {N : ℕ} (T : Fin N → ℝ) : ℝ := totalDelay T / (N : ℝ)

/-- Unfolding characterization for `averageDelay`. -/
theorem averageDelay_def {N : ℕ} (T : Fin N → ℝ) :
    averageDelay T = totalDelay T / (N : ℝ) := by rfl

/-- For $N > 0$, average delay is nonnegative when all departure delays are nonnegative. -/
theorem averageDelay_nonneg {N : ℕ} {T : Fin N → ℝ} (hN : 0 < N) (hT : ∀ i, 0 ≤ T i) :
    0 ≤ averageDelay T := by
  rw [averageDelay_def]; exact div_nonneg (totalDelay_nonneg hT) (Nat.cast_pos.mpr hN).le

/-- For $N > 0$, minimizing `averageDelay` is equivalent to minimizing `totalDelay`. -/
theorem averageDelay_le_averageDelay_iff {N : ℕ} (hN : 0 < N) (T₁ T₂ : Fin N → ℝ) :
    averageDelay T₁ ≤ averageDelay T₂ ↔ totalDelay T₁ ≤ totalDelay T₂ := by
  rw [averageDelay_def, averageDelay_def]; exact div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)

/-- Sum of squared residuals $\sum_{k} (y_k - \hat{y}_k)^2$ between observed and predicted
values. -/
def sumSquaredResiduals {M : ℕ} (observed predicted : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, (observed k - predicted k) ^ 2

/-- Unfolding characterization for `sumSquaredResiduals`. -/
theorem sumSquaredResiduals_def {M : ℕ} (observed predicted : Fin M → ℝ) :
    sumSquaredResiduals observed predicted = ∑ k : Fin M, (observed k - predicted k) ^ 2 := by rfl

/-- Sum of squared residuals is always nonnegative. -/
theorem sumSquaredResiduals_nonneg {M : ℕ} (observed predicted : Fin M → ℝ) :
    0 ≤ sumSquaredResiduals observed predicted := by
  rw [sumSquaredResiduals_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Sum of squared residuals vanishes if and only if the observed and predicted vectors agree. -/
theorem sumSquaredResiduals_eq_zero_iff {M : ℕ} (observed predicted : Fin M → ℝ) :
    sumSquaredResiduals observed predicted = 0 ↔ observed = predicted := by
  rw [sumSquaredResiduals_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))),
    fun h k _ ↦ by rw [h, sub_self, sq_eq_zero_iff]⟩

/-- Constrained set of conflict-free departure schedules lying in `[0, tFinal]` for every agent. -/
def feasibleSchedules {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (F : Fin N → Flight E) (h tFinal : ℝ) : Set (Fin N → ℝ) :=
  {T | (∀ i, T i ∈ Set.Icc 0 tFinal) ∧ IsMultiAgentConflictFree F h T}

/-- Membership characterization for `feasibleSchedules`. -/
theorem mem_feasibleSchedules_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (F : Fin N → Flight E) (h tFinal : ℝ) (T : Fin N → ℝ) :
    T ∈ feasibleSchedules F h tFinal ↔
      (∀ i, T i ∈ Set.Icc 0 tFinal) ∧ IsMultiAgentConflictFree F h T := by rfl

section ConstrainedOptimization

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of multi-agent conflict-free schedules is closed in `Fin N → ℝ`. -/
theorem isClosed_isMultiAgentConflictFree {N : ℕ} (F : Fin N → Flight E) (h : ℝ) :
    IsClosed {T : Fin N → ℝ | IsMultiAgentConflictFree F h T} := by
  have heq : {T : Fin N → ℝ | IsMultiAgentConflictFree F h T} =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≠ j) (τ : ℝ),
        {T : Fin N → ℝ | h ≤ ‖(F i).position (τ - T i) - (F j).position (τ - T j)‖} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isMultiAgentConflictFree_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun τ ↦ ?_
  have hcont : Continuous (fun T : Fin N → ℝ ↦
      ‖(F i).position (τ - T i) - (F j).position (τ - T j)‖) := by
    simp_rw [Flight.position_def]
    exact ((continuous_const.add ((continuous_const.sub (continuous_apply i)).smul
      continuous_const)).sub (continuous_const.add ((continuous_const.sub
        (continuous_apply j)).smul continuous_const))).norm
  exact isClosed_Ici.preimage hcont

/-- The constrained feasible schedule set `feasibleSchedules F h tFinal` is compact. -/
theorem isCompact_feasibleSchedules {N : ℕ} (F : Fin N → Flight E) (h tFinal : ℝ) :
    IsCompact (feasibleSchedules F h tFinal) := by
  have heq : feasibleSchedules F h tFinal =
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) tFinal) ∩
        {T : Fin N → ℝ | IsMultiAgentConflictFree F h T} := by
    ext T; simp only [mem_feasibleSchedules_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_const, Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_isMultiAgentConflictFree F h)

/-- Whenever `feasibleSchedules F h tFinal` is nonempty, `totalDelay` attains its global minimum
on `feasibleSchedules F h tFinal`. -/
theorem exists_isLeast_totalDelay_feasibleSchedules {N : ℕ} (F : Fin N → Flight E) (h tFinal : ℝ)
    (hFeas : (feasibleSchedules F h tFinal).Nonempty) :
    ∃ T_opt ∈ feasibleSchedules F h tFinal,
      IsLeast (totalDelay '' feasibleSchedules F h tFinal) (totalDelay T_opt) := by
  obtain ⟨T_opt, hMem, hMin⟩ := (isCompact_feasibleSchedules F h tFinal).exists_isMinOn hFeas
    continuous_totalDelay.continuousOn
  exact ⟨T_opt, hMem, ⟨T_opt, hMem, rfl⟩, by rintro _ ⟨T, hT, rfl⟩; exact hMin hT⟩

/-- For $N > 0$, whenever `feasibleSchedules F h tFinal` is nonempty, `averageDelay` attains its
global minimum on `feasibleSchedules F h tFinal`. -/
theorem exists_isLeast_averageDelay_feasibleSchedules {N : ℕ} (F : Fin N → Flight E) (h tFinal : ℝ)
    (hN : 0 < N) (hFeas : (feasibleSchedules F h tFinal).Nonempty) :
    ∃ T_opt ∈ feasibleSchedules F h tFinal,
      IsLeast (averageDelay '' feasibleSchedules F h tFinal) (averageDelay T_opt) := by
  obtain ⟨T_opt, hMem, hLeast⟩ := exists_isLeast_totalDelay_feasibleSchedules F h tFinal hFeas
  refine ⟨T_opt, hMem, ⟨T_opt, hMem, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (averageDelay_le_averageDelay_iff hN T_opt T).mpr (hLeast.2 ⟨T, hT, rfl⟩)

/-- For $N > 0$, every global minimizer of `totalDelay` on `feasibleSchedules F h tFinal` has at
least one flight departing at time $0$. -/
theorem exists_eq_zero_of_isLeast_totalDelay_feasibleSchedules {N : ℕ} (F : Fin N → Flight E)
    {h tFinal : ℝ} (hN : 0 < N) {T_opt : Fin N → ℝ}
    (hMem : T_opt ∈ feasibleSchedules F h tFinal)
    (hLeast : IsLeast (totalDelay '' feasibleSchedules F h tFinal) (totalDelay T_opt)) :
    ∃ i : Fin N, T_opt i = 0 := by
  have hNonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ T_opt hNonempty
  refine ⟨i₀, ?_⟩
  have hIcc := ((mem_feasibleSchedules_iff F h tFinal T_opt).mp hMem).1
  have hCF := ((mem_feasibleSchedules_iff F h tFinal T_opt).mp hMem).2
  by_contra hne
  have hpos : 0 < T_opt i₀ := lt_of_le_of_ne (hIcc i₀).1 (Ne.symm hne)
  let T' : Fin N → ℝ := fun i ↦ T_opt i + (-T_opt i₀)
  have hT'_mem : T' ∈ feasibleSchedules F h tFinal := by
    rw [mem_feasibleSchedules_iff]
    refine ⟨fun i ↦ ⟨?_, ?_⟩, (isMultiAgentConflictFree_add_const F h (-T_opt i₀) T_opt).mpr hCF⟩
    · have := hi₀ i (Finset.mem_univ i); dsimp only [T']; linarith
    · have := (hIcc i).2; dsimp only [T']; linarith
  have hle : totalDelay T_opt ≤ totalDelay T' := hLeast.2 ⟨T', hT'_mem, rfl⟩
  have hsum : totalDelay T' = totalDelay T_opt - (N : ℝ) * T_opt i₀ := by
    rw [totalDelay_def, totalDelay_def]
    simp only [T', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hmul : 0 < (N : ℝ) * T_opt i₀ := mul_pos (Nat.cast_pos.mpr hN) hpos
  linarith

end ConstrainedOptimization

/-! ### Algorithm 1: Greedy Sequential PCA Interval Elimination -/

/-- Open interval `(tA + pcaRootLower fA fB h, tA + pcaRootUpper fA fB h)` of departure delays for
flight $B$ that conflict with flight $A$ departing at $t_A$. -/
noncomputable def shiftedConflictInterval (fA fB : Flight2D) (h tA : ℝ) : Set ℝ :=
  Set.Ioo (tA + pcaRootLower fA fB h) (tA + pcaRootUpper fA fB h)

/-- Unfolding characterization for `shiftedConflictInterval`. -/
theorem shiftedConflictInterval_def (fA fB : Flight2D) (h tA : ℝ) :
    shiftedConflictInterval fA fB h tA =
      Set.Ioo (tA + pcaRootLower fA fB h) (tA + pcaRootUpper fA fB h) := by rfl

/-- Membership characterization for `shiftedConflictInterval`. -/
@[simp, grind =]
theorem mem_shiftedConflictInterval_iff (fA fB : Flight2D) (h tA tB : ℝ) :
    tB ∈ shiftedConflictInterval fA fB h tA ↔
      tA + pcaRootLower fA fB h < tB ∧ tB < tA + pcaRootUpper fA fB h := by rfl

/-- Membership in `shiftedConflictInterval` reduces to `pcaConflictInterval` at `tB - tA`. -/
theorem mem_shiftedConflictInterval_iff_sub_mem (fA fB : Flight2D) (h tA tB : ℝ) :
    tB ∈ shiftedConflictInterval fA fB h tA ↔ tB - tA ∈ pcaConflictInterval fA fB h := by
  rw [mem_shiftedConflictInterval_iff, mem_pcaConflictInterval_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For non-collinear velocities and $h > 0$, avoiding `shiftedConflictInterval` is equivalent to
pairwise conflict avoidance at delay difference `tB - tA`. -/
theorem notMem_shiftedConflictInterval_iff {fA fB : Flight2D} {h : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 < h) (tA tB : ℝ) :
    tB ∉ shiftedConflictInterval fA fB h tA ↔ IsPairwiseConflictFree fA fB h (tB - tA) := by
  rw [mem_shiftedConflictInterval_iff_sub_mem,
    ← isPairwiseConflictFree_iff_notMem_pcaConflictInterval hCross hh]

/-- Candidate conflict-free departure horizon for agent `j` within `[0, tFinal]` after removing
the shifted conflict intervals of all earlier agents `i < j` under schedule `T`. -/
noncomputable def agentFeasibleHorizon {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) : Set ℝ :=
  Set.Icc 0 tFinal \ ⋃ (i : Fin N) (_ : i < j), shiftedConflictInterval (F i) (F j) h (T i)

/-- Unfolding characterization for `agentFeasibleHorizon`. -/
theorem agentFeasibleHorizon_def {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) :
    agentFeasibleHorizon F h tFinal T j =
      Set.Icc 0 tFinal \
        ⋃ (i : Fin N) (_ : i < j), shiftedConflictInterval (F i) (F j) h (T i) := by rfl

/-- Membership characterization for `agentFeasibleHorizon`. -/
theorem mem_agentFeasibleHorizon_iff {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    t ∈ agentFeasibleHorizon F h tFinal T j ↔
      t ∈ Set.Icc 0 tFinal ∧
        ∀ i : Fin N, i < j → t ∉ shiftedConflictInterval (F i) (F j) h (T i) := by
  rw [agentFeasibleHorizon_def, Set.mem_sdiff, Set.mem_iUnion]
  push Not
  simp only [Set.mem_iUnion, exists_prop, not_and]

/-- `agentFeasibleHorizon` at agent `j` depends only on schedule values at indices `i < j`. -/
theorem agentFeasibleHorizon_congr {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    {T₁ T₂ : Fin N → ℝ} {j : Fin N} (hEq : ∀ i : Fin N, i < j → T₁ i = T₂ i) :
    agentFeasibleHorizon F h tFinal T₁ j = agentFeasibleHorizon F h tFinal T₂ j := by
  ext t; simp only [mem_agentFeasibleHorizon_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun i hij ↦ by rw [hEq i hij]

/-- `agentFeasibleHorizon` is compact as the difference of `[0, tFinal]` and a union of open
intervals. -/
theorem isCompact_agentFeasibleHorizon {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) : IsCompact (agentFeasibleHorizon F h tFinal T j) := by
  rw [agentFeasibleHorizon_def]
  exact isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-- Whenever `agentFeasibleHorizon` is nonempty, its infimum `sInf` is its least element. -/
theorem isLeast_csInf_agentFeasibleHorizon {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) (hH : (agentFeasibleHorizon F h tFinal T j).Nonempty) :
    IsLeast (agentFeasibleHorizon F h tFinal T j) (sInf (agentFeasibleHorizon F h tFinal T j)) := by
  have hCompact := isCompact_agentFeasibleHorizon F h tFinal T j
  exact ⟨hCompact.isClosed.csInf_mem hH hCompact.bddBelow, fun _ hx ↦ csInf_le hCompact.bddBelow hx⟩

/-- Whenever `agentFeasibleHorizon` is nonempty, its least element is either $0$ or an upper
conflict root `T i + pcaRootUpper (F i) (F j) h` of some earlier agent `i < j`. -/
theorem csInf_agentFeasibleHorizon_eq_zero_or_exists_upper {N : ℕ} (F : Fin N → Flight2D)
    (h tFinal : ℝ) (T : Fin N → ℝ) (j : Fin N)
    (hH : (agentFeasibleHorizon F h tFinal T j).Nonempty) :
    sInf (agentFeasibleHorizon F h tFinal T j) = 0 ∨
      ∃ i : Fin N, i < j ∧
        sInf (agentFeasibleHorizon F h tFinal T j) = T i + pcaRootUpper (F i) (F j) h := by
  by_contra hNot; push Not at hNot; obtain ⟨hs_ne, hNoUpper⟩ := hNot
  set s := sInf (agentFeasibleHorizon F h tFinal T j)
  have hsLeast := isLeast_csInf_agentFeasibleHorizon F h tFinal T j hH
  have hsMem := (mem_agentFeasibleHorizon_iff F h tFinal T j s).mp hsLeast.1
  have hs_pos : 0 < s := lt_of_le_of_ne hsMem.1.1 hs_ne.symm
  let δ : Fin N → ℝ := fun i ↦
    if i < j ∧ T i + pcaRootUpper (F i) (F j) h < s then
      s - (T i + pcaRootUpper (F i) (F j) h)
    else s
  let B : Finset ℝ := insert s (Finset.univ.image δ)
  let m : ℝ := B.min' (Finset.insert_nonempty _ _)
  have hm_pos : 0 < m := by
    have hδ : ∀ i : Fin N, 0 < δ i := fun i ↦ by
      dsimp only [δ]; split_ifs with hc <;> [exact sub_pos.mpr hc.2; exact hs_pos]
    have hmem := Finset.min'_mem B (Finset.insert_nonempty _ _)
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨i, _, h1⟩
    · change 0 < B.min' _; rw [h1]; exact hs_pos
    · change 0 < B.min' _; rw [← h1]; exact hδ i
  have hm_le_s : m ≤ s := Finset.min'_le B s (Finset.mem_insert_self _ _)
  have hs_sub_mem : s - m / 2 ∈ agentFeasibleHorizon F h tFinal T j := by
    rw [mem_agentFeasibleHorizon_iff]
    refine ⟨⟨by linarith, by linarith [hsMem.1.2]⟩, fun i hij ↦ ?_⟩
    rw [mem_shiftedConflictInterval_iff]; push Not
    have hnot_i := hsMem.2 i hij; rw [mem_shiftedConflictInterval_iff] at hnot_i; push Not at hnot_i
    intro hlt
    have hupper_lt : T i + pcaRootUpper (F i) (F j) h < s :=
      lt_of_le_of_ne (hnot_i (lt_trans hlt (sub_lt_self s (half_pos hm_pos)))) (hNoUpper i hij).symm
    have hδ_eq : δ i = s - (T i + pcaRootUpper (F i) (F j) h) := by
      dsimp only [δ]; split_ifs with hc <;> [rfl; exact absurd ⟨hij, hupper_lt⟩ hc]
    have hm_le_δ : m ≤ δ i := Finset.min'_le B (δ i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ i)))
    linarith
  linarith [hsLeast.2 hs_sub_mem]

private noncomputable def pcaScheduleAux {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) :
    ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    if hk : k < N then
      sInf (agentFeasibleHorizon F h tFinal
        (fun i : Fin N ↦ if hi : i.1 < k then rec i.1 hi else 0) ⟨k, hk⟩)
    else 0

/-- Greedy sequential multi-agent PCA schedule assigning to each agent `j` the earliest feasible
departure time `sInf (agentFeasibleHorizon ... j)`. -/
noncomputable def pcaMultiAgentSchedule {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) :
    Fin N → ℝ :=
  fun j ↦ pcaScheduleAux F h tFinal j.1

/-- Recursive defining equation for `pcaMultiAgentSchedule` at every turn `j : Fin N`. -/
theorem pcaMultiAgentSchedule_apply {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) (j : Fin N) :
    pcaMultiAgentSchedule F h tFinal j =
      sInf (agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j) := by
  dsimp only [pcaMultiAgentSchedule, pcaScheduleAux]
  rw [WellFounded.fix_eq]; split_ifs with h'
  · congr 1; refine agentFeasibleHorizon_congr F h tFinal fun i hij ↦ ?_
    split_ifs with hi <;> [rfl; exact absurd hij hi]
  · exact absurd j.2 h'

/-- For $N > 0$ and $0 \le t_{\mathrm{final}}$, the first scheduled flight departs at $0$. -/
theorem pcaMultiAgentSchedule_zero {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (hN : 0 < N) (ht : 0 ≤ tFinal) :
    pcaMultiAgentSchedule F h tFinal ⟨0, hN⟩ = 0 := by
  rw [pcaMultiAgentSchedule_apply]
  have hHorizon : agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) ⟨0, hN⟩ =
      Set.Icc 0 tFinal := by
    ext t; rw [mem_agentFeasibleHorizon_iff]
    exact ⟨fun ⟨htIcc, _⟩ ↦ htIcc, fun htIcc ↦ ⟨htIcc, fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)⟩⟩
  rw [hHorizon]
  exact le_antisymm (csInf_le bddBelow_Icc (Set.left_mem_Icc.mpr ht))
    (le_csInf (Set.nonempty_Icc.mpr ht) fun _ hx ↦ hx.1)

/-- Explicit closed-form horizon upper bound summing positive off-diagonal pairwise upper conflict
roots across distinct pairs `i ≠ k`, guaranteeing nonempty per-agent horizons throughout
`pcaMultiAgentSchedule` across all flight permutations. -/
noncomputable def sufficientHorizon {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) : ℝ :=
  ∑ k : Fin N, ∑ i : Fin N, if i = k then 0 else max 0 (pcaRootUpper (F i) (F k) h)

/-- Unfolding characterization for `sufficientHorizon`. -/
theorem sufficientHorizon_def {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) :
    sufficientHorizon F h =
      ∑ k : Fin N, ∑ i : Fin N, if i = k then 0 else max 0 (pcaRootUpper (F i) (F k) h) := by
  rfl

/-- `sufficientHorizon` is always nonnegative. -/
theorem sufficientHorizon_nonneg {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) :
    0 ≤ sufficientHorizon F h := by
  rw [sufficientHorizon_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact le_max_left 0 _]

private noncomputable def horizonRow {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) (k : Fin N) : ℝ :=
  ∑ i : Fin N, if i = k then 0 else max 0 (pcaRootUpper (F i) (F k) h)

private theorem horizonRow_nonneg {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) (k : Fin N) :
    0 ≤ horizonRow F h k :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact le_max_left 0 _]

private noncomputable def horizonPrefix {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, if k ≤ j then horizonRow F h k else 0

private theorem horizonPrefix_nonneg {N : ℕ} (F : Fin N → Flight2D) (h : ℝ) (j : Fin N) :
    0 ≤ horizonPrefix F h j :=
  Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact horizonRow_nonneg F h k; exact le_rfl]

private theorem horizonPrefix_le_sufficientHorizon {N : ℕ} (F : Fin N → Flight2D) (h : ℝ)
    (j : Fin N) : horizonPrefix F h j ≤ sufficientHorizon F h := by
  rw [horizonPrefix, sufficientHorizon_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact horizonRow_nonneg F h k]

private theorem horizonPrefix_lt_add_row_le {N : ℕ} (F : Fin N → Flight2D) (h : ℝ)
    {i j : Fin N} (hij : i < j) :
    horizonPrefix F h i + horizonRow F h j ≤ horizonPrefix F h j := by
  have hsum_le : horizonPrefix F h i ≤ ∑ k : Fin N, if k < j then horizonRow F h k else 0 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt h₁ hij) h₂
    · exact horizonRow_nonneg F h k
    · exact le_rfl
  have hpoint : ∀ k : Fin N,
      (if k ≤ j then horizonRow F h k else 0) =
        (if k < j then horizonRow F h k else 0) + (if k = j then horizonRow F h k else 0) := by
    intro k
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · simp [hlt.le, hlt, hlt.ne]
    · simp
    · simp [hgt.not_ge, hgt.not_gt, hgt.ne']
  have hdecomp : horizonPrefix F h j =
      (∑ k : Fin N, if k < j then horizonRow F h k else 0) + horizonRow F h j := by
    rw [horizonPrefix]
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  linarith

private theorem pcaMultiAgentSchedule_le_horizonPrefix {N : ℕ} (F : Fin N → Flight2D)
    {h tFinal : ℝ} (hBound : sufficientHorizon F h ≤ tFinal) :
    ∀ m : ℕ, ∀ hm : m < N,
      horizonPrefix F h ⟨m, hm⟩ ∈
        agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) ⟨m, hm⟩ ∧
      pcaMultiAgentSchedule F h tFinal ⟨m, hm⟩ ≤ horizonPrefix F h ⟨m, hm⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; let j : Fin N := ⟨m, hm⟩
    have hmem : horizonPrefix F h j ∈
        agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j := by
      rw [mem_agentFeasibleHorizon_iff]
      refine ⟨⟨horizonPrefix_nonneg F h j,
          (horizonPrefix_le_sufficientHorizon F h j).trans hBound⟩, fun i hij ↦ ?_⟩
      rw [mem_shiftedConflictInterval_iff]; push Not; intro _
      have hi_le := (ih i.1 hij i.2).2
      have hterm_le :
          (if i = j then 0 else max 0 (pcaRootUpper (F i) (F j) h)) ≤ horizonRow F h j :=
        Finset.single_le_sum
          (f := fun r ↦ if r = j then 0 else max 0 (pcaRootUpper (F r) (F j) h))
          (fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact le_max_left 0 _]) (Finset.mem_univ i)
      split_ifs at hterm_le with heq
      · exact absurd heq hij.ne
      · have hrow_le : pcaRootUpper (F i) (F j) h ≤ horizonRow F h j :=
          (le_max_right 0 _).trans hterm_le
        linarith [horizonPrefix_lt_add_row_le F h hij]
    refine ⟨hmem, ?_⟩
    rw [pcaMultiAgentSchedule_apply]
    exact (isLeast_csInf_agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j
      ⟨horizonPrefix F h j, hmem⟩).2 hmem

/-- Under `sufficientHorizon F h ≤ tFinal`, every agent's feasible horizon along
`pcaMultiAgentSchedule` is nonempty. -/
theorem agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty {N : ℕ} (F : Fin N → Flight2D)
    {h tFinal : ℝ} (hBound : sufficientHorizon F h ≤ tFinal) (j : Fin N) :
    (agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j).Nonempty :=
  ⟨horizonPrefix F h j, (pcaMultiAgentSchedule_le_horizonPrefix F hBound j.1 j.2).1⟩

/-- Main soundness theorem for sequential PCA: for pairwise non-collinear flights, $h > 0$, and
`sufficientHorizon F h ≤ tFinal`, `pcaMultiAgentSchedule F h tFinal` belongs to
`feasibleSchedules F h tFinal`. -/
theorem pcaMultiAgentSchedule_mem_feasibleSchedules {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) :
    pcaMultiAgentSchedule F h tFinal ∈ feasibleSchedules F h tFinal := by
  rw [mem_feasibleSchedules_iff]
  have hAgentMem : ∀ j : Fin N,
      pcaMultiAgentSchedule F h tFinal j ∈
        agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j := fun j ↦ by
    rw [pcaMultiAgentSchedule_apply]
    exact (isLeast_csInf_agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j
      (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound j)).1
  refine ⟨fun j ↦ ((mem_agentFeasibleHorizon_iff F h tFinal _ j _).mp (hAgentMem j)).1, ?_⟩
  rw [isMultiAgentConflictFree_iff_lt]
  intro i j hij
  exact (notMem_shiftedConflictInterval_iff (hCross i j hij.ne) hh _ _).mp
    (((mem_agentFeasibleHorizon_iff F h tFinal _ j _).mp (hAgentMem j)).2 i hij)

/-- Stepwise optimality of sequential PCA: at each turn `j`, `pcaMultiAgentSchedule F h tFinal j` is
the least time in `[0, tFinal]` that avoids conflicts with all already scheduled flights `i < j`. -/
theorem isLeast_pcaMultiAgentSchedule_step {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) (j : Fin N) :
    IsLeast
      {t ∈ Set.Icc 0 tFinal |
        ∀ i : Fin N, i < j →
          IsPairwiseConflictFree (F i) (F j) h (t - pcaMultiAgentSchedule F h tFinal i)}
      (pcaMultiAgentSchedule F h tFinal j) := by
  have hSetEq :
      {t ∈ Set.Icc 0 tFinal |
        ∀ i : Fin N, i < j →
          IsPairwiseConflictFree (F i) (F j) h (t - pcaMultiAgentSchedule F h tFinal i)} =
      agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j := by
    ext t; rw [Set.mem_ofPred_eq, mem_agentFeasibleHorizon_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun i hij ↦
      (notMem_shiftedConflictInterval_iff (hCross i j hij.ne) hh _ _).symm
  rw [hSetEq, pcaMultiAgentSchedule_apply]
  exact isLeast_csInf_agentFeasibleHorizon F h tFinal (pcaMultiAgentSchedule F h tFinal) j
    (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound j)

/-- At each sequential PCA turn `j`, either flight `j` departs immediately at `0` or its relative
delay `T j - T i` against some earlier flight `i < j` equals `pcaRootUpper (F i) (F j) h`,
yielding tangential buffer passage at distance `h` with orthogonal relative velocity at closest
approach. -/
theorem pcaMultiAgentSchedule_eq_zero_or_tangential {N : ℕ} (F : Fin N → Flight2D) {h tFinal : ℝ}
    (hCross : ∀ i j : Fin N, i ≠ j → cross2D (F i).velocity (F j).velocity ≠ 0)
    (hh : 0 < h) (hBound : sufficientHorizon F h ≤ tFinal) (j : Fin N) :
    pcaMultiAgentSchedule F h tFinal j = 0 ∨
      ∃ i : Fin N, i < j ∧
        let td := pcaMultiAgentSchedule F h tFinal j - pcaMultiAgentSchedule F h tFinal i
        td = pcaRootUpper (F i) (F j) h ∧
          ‖relPosition (F i) (F j) td (closestApproachTime (F i) (F j) td)‖ = h ∧
          ⟪relVelocity (F i) (F j),
            relPosition (F i) (F j) td (closestApproachTime (F i) (F j) td)⟫_ℝ = 0 := by
  have hCases := csInf_agentFeasibleHorizon_eq_zero_or_exists_upper F h tFinal
    (pcaMultiAgentSchedule F h tFinal) j
    (agentFeasibleHorizon_pcaMultiAgentSchedule_nonempty F hBound j)
  rw [← pcaMultiAgentSchedule_apply F h tFinal j] at hCases
  rcases hCases with hzero | ⟨i, hij, hEq⟩
  · exact Or.inl hzero
  · right
    refine ⟨i, hij, ?_⟩
    have htd : pcaMultiAgentSchedule F h tFinal j - pcaMultiAgentSchedule F h tFinal i =
        pcaRootUpper (F i) (F j) h := by linarith
    have hTang := tangential_passage_at_pcaRoots (hCross i j hij.ne) hh (Or.inr htd)
    exact ⟨htd, hTang.2.1, hTang.2.2⟩

/-! ### Algorithm 1 Horizon Erratum Witness -/

/-- Un-reset persistent horizon accumulating conflict-interval deletions across turns `k ≤ j`
without reinitializing `[0, tFinal]` inside the outer agent loop. -/
noncomputable def persistentHorizon {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) : Set ℝ :=
  Set.Icc 0 tFinal \
    ⋃ (k : Fin N) (_ : k ≤ j) (i : Fin N) (_ : i < k),
      shiftedConflictInterval (F i) (F k) h (T i)

/-- Unfolding characterization for `persistentHorizon`. -/
theorem persistentHorizon_def {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) :
    persistentHorizon F h tFinal T j =
      Set.Icc 0 tFinal \
        ⋃ (k : Fin N) (_ : k ≤ j) (i : Fin N) (_ : i < k),
          shiftedConflictInterval (F i) (F k) h (T i) := by rfl

/-- Membership characterization for `persistentHorizon`. -/
theorem mem_persistentHorizon_iff {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    t ∈ persistentHorizon F h tFinal T j ↔
      t ∈ Set.Icc 0 tFinal ∧
        ∀ k : Fin N, k ≤ j → ∀ i : Fin N, i < k →
          t ∉ shiftedConflictInterval (F i) (F k) h (T i) := by
  rw [persistentHorizon_def, Set.mem_sdiff]
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]

/-- `persistentHorizon` at agent `j` depends only on schedule values at indices `i < j`. -/
theorem persistentHorizon_congr {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    {T₁ T₂ : Fin N → ℝ} {j : Fin N} (hEq : ∀ i : Fin N, i < j → T₁ i = T₂ i) :
    persistentHorizon F h tFinal T₁ j = persistentHorizon F h tFinal T₂ j := by
  ext t; simp only [mem_persistentHorizon_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun k hkj ↦ forall₂_congr fun i hik ↦ by
    rw [hEq i (lt_of_lt_of_le hik hkj)]

private noncomputable def printedAlg1ScheduleAux {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) :
    ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    if hk : k < N then
      sInf (persistentHorizon F h tFinal
        (fun i : Fin N ↦ if hi : i.1 < k then rec i.1 hi else 0) ⟨k, hk⟩)
    else 0

/-- Literal un-reset Algorithm 1 schedule assigning to each agent `j` the infimum
`sInf (persistentHorizon ... j)` of the cumulative un-reset horizon. -/
noncomputable def printedAlg1Schedule {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) :
    Fin N → ℝ :=
  fun j ↦ printedAlg1ScheduleAux F h tFinal j.1

/-- Recursive defining equation for `printedAlg1Schedule` at every turn `j : Fin N`. -/
theorem printedAlg1Schedule_apply {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ) (j : Fin N) :
    printedAlg1Schedule F h tFinal j =
      sInf (persistentHorizon F h tFinal (printedAlg1Schedule F h tFinal) j) := by
  dsimp only [printedAlg1Schedule, printedAlg1ScheduleAux]
  rw [WellFounded.fix_eq]; split_ifs with h'
  · congr 1; refine persistentHorizon_congr F h tFinal fun i hij ↦ ?_
    split_ifs with hi <;> [rfl; exact absurd hij hi]
  · exact absurd j.2 h'

/-- At turn `0`, `printedAlg1Schedule` agrees with `pcaMultiAgentSchedule`. -/
theorem printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero {N : ℕ} (F : Fin N → Flight2D)
    (h tFinal : ℝ) (hN : 0 < N) :
    printedAlg1Schedule F h tFinal ⟨0, hN⟩ = pcaMultiAgentSchedule F h tFinal ⟨0, hN⟩ := by
  rw [printedAlg1Schedule_apply, pcaMultiAgentSchedule_apply]
  congr 1; ext t
  rw [mem_persistentHorizon_iff, mem_agentFeasibleHorizon_iff]
  refine and_congr_right fun _ ↦
    ⟨fun _ i hi ↦ absurd hi (Nat.not_lt_zero i.1), fun _ k hkj i hik ↦ ?_⟩
  have hk0 : k.1 = 0 := Nat.le_zero.mp hkj
  exact absurd (hk0 ▸ hik) (Nat.not_lt_zero i.1)

/-- At turn `1`, `printedAlg1Schedule` agrees with `pcaMultiAgentSchedule`. -/
theorem printedAlg1Schedule_eq_pcaMultiAgentSchedule_one {N : ℕ} (F : Fin N → Flight2D)
    (h tFinal : ℝ) (hN : 1 < N) :
    printedAlg1Schedule F h tFinal ⟨1, hN⟩ = pcaMultiAgentSchedule F h tFinal ⟨1, hN⟩ := by
  have h0 := printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero F h tFinal (Nat.zero_lt_of_lt hN)
  rw [printedAlg1Schedule_apply, pcaMultiAgentSchedule_apply]
  congr 1; ext t
  rw [mem_persistentHorizon_iff, mem_agentFeasibleHorizon_iff]
  refine and_congr_right fun _ ↦ ⟨fun hper i hi ↦ ?_, fun hage k hkj i hik ↦ ?_⟩
  · have hi0 : i = ⟨0, Nat.zero_lt_of_lt hN⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0
    have h1 := hper ⟨1, hN⟩ le_rfl ⟨0, Nat.zero_lt_of_lt hN⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rwa [h0] at h1
  · have hk_le : k.1 ≤ 1 := hkj
    have hi_lt : i.1 < k.1 := hik
    have hi0 : i = ⟨0, Nat.zero_lt_of_lt hN⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_le hi_lt hk_le))
    have hk1 : k = ⟨1, hN⟩ :=
      Fin.ext (le_antisymm hk_le (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hi_lt)))
    subst hi0; subst hk1
    have h1 := hage ⟨0, Nat.zero_lt_of_lt hN⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rwa [← h0] at h1

/-- Three-flight opposing-direction intended-domain witness in $[0, 20]^2$ demonstrating the
difference between per-agent horizon resets and a persistent un-reset horizon at valid
mission-completion horizon $t_{\mathrm{final}} = 30$ and all $t_{\mathrm{final}} \ge 30$. -/
noncomputable def errata3Flights : Fin 3 → Flight2D :=
  ![errataFlightA, ⟨vec2 20 6, vec2 (-5 / 4) (1 / 2)⟩,
    ⟨vec2 20 (19 / 2), vec2 (-5 / 4) (1 / 4)⟩]

/-- Unfolding characterization for `errata3Flights`. -/
theorem errata3Flights_def :
    errata3Flights =
      ![errataFlightA, ⟨vec2 20 6, vec2 (-5 / 4) (1 / 2)⟩,
        ⟨vec2 20 (19 / 2), vec2 (-5 / 4) (1 / 4)⟩] := by
  rfl

private theorem errata3_0 : errata3Flights 0 = errataFlightA := rfl
private theorem errata3_1 : errata3Flights 1 = ⟨vec2 20 6, vec2 (-5 / 4) (1 / 2)⟩ := rfl
private theorem errata3_2 : errata3Flights 2 = ⟨vec2 20 (19 / 2), vec2 (-5 / 4) (1 / 4)⟩ := rfl

private theorem norm_vec2_mem_Icc {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ b ^ 2) :
    ‖vec2 x y‖ ∈ Set.Icc a b := by
  have hsq : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := norm_sq_vec2 x y
  exact ⟨(sq_le_sq₀ ha (norm_nonneg _)).mp (hsq ▸ hlo),
    (sq_le_sq₀ (norm_nonneg _) hb).mp (hsq ▸ hhi)⟩

/-- All three flights of `errata3Flights` connect boundary vertiports of $[0, 20]^2$ with travel
durations in $[15, 30]$, speeds in $[0.66, 1.89]$, pairwise interior nominal trajectory
intersections inside $[0, 20]^2$, and pairwise non-collinear velocities. -/
theorem errata3Flights_intended_domain :
    ((errata3Flights 0).initialPos = vec2 0 10 ∧ (errata3Flights 0).position 25 = vec2 20 10 ∧
      (25 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(errata3Flights 0).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((errata3Flights 1).initialPos = vec2 20 6 ∧ (errata3Flights 1).position 16 = vec2 0 14 ∧
      (16 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(errata3Flights 1).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    ((errata3Flights 2).initialPos = vec2 20 (19 / 2) ∧
      (errata3Flights 2).position 16 = vec2 0 (27 / 2) ∧ (16 : ℝ) ∈ Set.Icc 15 30 ∧
      ‖(errata3Flights 2).velocity‖ ∈ Set.Icc (66 / 100 : ℝ) (189 / 100)) ∧
    (((errata3Flights 0).position (25 / 2) = vec2 10 10 ∧
        (errata3Flights 1).position 8 = vec2 10 10) ∧
      ((errata3Flights 0).position (175 / 8) = vec2 (35 / 2) 10 ∧
        (errata3Flights 2).position 2 = vec2 (35 / 2) 10) ∧
      ((errata3Flights 1).position 14 = vec2 (5 / 2) 13 ∧
        (errata3Flights 2).position 14 = vec2 (5 / 2) 13)) ∧
    (∀ i j : Fin 3, i ≠ j →
      cross2D (errata3Flights i).velocity (errata3Flights j).velocity ≠ 0) := by
  refine ⟨⟨errataFlightA_boundary_and_duration.1, errataFlightA_boundary_and_duration.2.1,
      by norm_num, norm_errataFlightA_velocity.2⟩,
    ⟨rfl, by rw [Flight.position_def, errata3_1, vec2_smul, vec2_add]; congr 1 <;> norm_num,
      by norm_num, norm_vec2_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨rfl, by rw [Flight.position_def, errata3_2, vec2_smul, vec2_add]; congr 1 <;> norm_num,
      by norm_num, norm_vec2_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨⟨errataFlights_nominal_intersection.1,
        by rw [Flight.position_def, errata3_1, vec2_smul, vec2_add]; congr 1 <;> norm_num⟩,
      ⟨by rw [Flight.position_def, errata3_0, errataFlightA_def, vec2_smul, vec2_add];
          congr 1 <;> norm_num,
        by rw [Flight.position_def, errata3_2, vec2_smul, vec2_add]; congr 1 <;> norm_num⟩,
      ⟨by rw [Flight.position_def, errata3_1, vec2_smul, vec2_add]; congr 1 <;> norm_num,
        by rw [Flight.position_def, errata3_2, vec2_smul, vec2_add]; congr 1 <;> norm_num⟩⟩, ?_⟩
  intro i j hij
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> decide
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
    try exact absurd rfl hij
  all_goals
    (try rw [errata3_0]); (try rw [errata3_1]); (try rw [errata3_2]);
    (try rw [errataFlightA_def]); rw [cross2D_vec2]; norm_num

private theorem pcaHalfWidth_le_of_sq_le {fA fB : Flight2D} {h w : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hsq : h ^ 2 * ‖relVelocity fA fB‖ ^ 2 ≤ w ^ 2 * (cross2D fA.velocity fB.velocity) ^ 2) :
    pcaHalfWidth fA fB h ≤ w := by
  rw [pcaHalfWidth_def, div_le_iff₀ (abs_pos.mpr hCross),
    ← sq_le_sq₀ (mul_nonneg hh (norm_nonneg _)) (mul_nonneg hw (abs_nonneg _)),
    mul_pow, mul_pow, sq_abs]
  exact hsq

private theorem lt_pcaHalfWidth_of_lt_sq {fA fB : Flight2D} {h w : ℝ}
    (hCross : cross2D fA.velocity fB.velocity ≠ 0) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hsq : w ^ 2 * (cross2D fA.velocity fB.velocity) ^ 2 < h ^ 2 * ‖relVelocity fA fB‖ ^ 2) :
    w < pcaHalfWidth fA fB h := by
  rw [pcaHalfWidth_def, lt_div_iff₀ (abs_pos.mpr hCross),
    ← sq_lt_sq₀ (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hh (norm_nonneg _)),
    mul_pow, mul_pow, sq_abs]
  exact hsq

private theorem pca_pair_calc {x₁ y₁ vx₁ vy₁ x₂ y₂ vx₂ vy₂ c cd u2 : ℝ}
    (fA fB : Flight2D) (hfA : fA = ⟨vec2 x₁ y₁, vec2 vx₁ vy₁⟩)
    (hfB : fB = ⟨vec2 x₂ y₂, vec2 vx₂ vy₂⟩)
    (hc : vx₁ * vy₂ - vy₁ * vx₂ = c := by norm_num) (hc_ne : c ≠ 0 := by norm_num)
    (hcd : -((vx₁ - vx₂) * (y₁ - y₂) - (vy₁ - vy₂) * (x₁ - x₂)) / c = cd := by norm_num)
    (hu : (vx₁ - vx₂) ^ 2 + (vy₁ - vy₂) ^ 2 = u2 := by norm_num) :
    cross2D fA.velocity fB.velocity = c ∧ cross2D fA.velocity fB.velocity ≠ 0 ∧
      pcaCenterDelay fA fB = cd ∧ ‖relVelocity fA fB‖ ^ 2 = u2 := by
  subst hfA; subst hfB
  have hv : cross2D (vec2 vx₁ vy₁) (vec2 vx₂ vy₂) = c := by rw [cross2D_vec2]; exact hc
  refine ⟨hv, hv.symm ▸ hc_ne, ?_, ?_⟩
  · rw [pcaCenterDelay_def, relVelocity_def, vec2_sub, vec2_sub, cross2D_vec2, cross2D_vec2, hc]
    exact hcd
  · rw [relVelocity_def, vec2_sub, norm_sq_vec2]; exact hu

private theorem errata3_bounds_01 :
    pcaCenterDelay (errata3Flights 0) (errata3Flights 1) = 9 / 2 ∧
      12 < pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH ∧
      pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH < 13 ∧
      pcaRootLower (errata3Flights 0) (errata3Flights 1) errataBufferH < 0 := by
  obtain ⟨hV, hc, hcd, hU⟩ := pca_pair_calc (errata3Flights 0) (errata3Flights 1)
    (by rw [errata3_0, errataFlightA_def]) errata3_1 (c := 2 / 5) (cd := 9 / 2) (u2 := 1781 / 400)
  have hh0 : 0 ≤ errataBufferH := by rw [errataBufferH_def]; norm_num
  have hlo := lt_pcaHalfWidth_of_lt_sq (h := errataBufferH) (w := 15 / 2) hc hh0 (by norm_num)
    (by rw [errataBufferH_def, hU, hV]; norm_num)
  have hhi := pcaHalfWidth_le_of_sq_le (h := errataBufferH) (w := 8) hc hh0 (by norm_num)
    (by rw [errataBufferH_def, hU, hV]; norm_num)
  refine ⟨hcd, ?_, ?_, ?_⟩ <;> [rw [pcaRootUpper_def, hcd];
    rw [pcaRootUpper_def, hcd]; rw [pcaRootLower_def, hcd]] <;> linarith

private theorem errata3_bounds_02 :
    pcaCenterDelay (errata3Flights 0) (errata3Flights 2) = 159 / 8 ∧
      3 < pcaRootLower (errata3Flights 0) (errata3Flights 2) errataBufferH ∧
      pcaRootLower (errata3Flights 0) (errata3Flights 2) errataBufferH < 5 ∧
      34 < pcaRootUpper (errata3Flights 0) (errata3Flights 2) errataBufferH ∧
      pcaRootUpper (errata3Flights 0) (errata3Flights 2) errataBufferH < 36 := by
  obtain ⟨hV, hc, hcd, hU⟩ := pca_pair_calc (errata3Flights 0) (errata3Flights 2)
    (by rw [errata3_0, errataFlightA_def]) errata3_2 (c := 1 / 5) (cd := 159 / 8) (u2 := 853 / 200)
  have hh0 : 0 ≤ errataBufferH := by rw [errataBufferH_def]; norm_num
  have hlo := lt_pcaHalfWidth_of_lt_sq (h := errataBufferH) (w := 15) hc hh0 (by norm_num)
    (by rw [errataBufferH_def, hU, hV]; norm_num)
  have hhi := pcaHalfWidth_le_of_sq_le (h := errataBufferH) (w := 16) hc hh0 (by norm_num)
    (by rw [errataBufferH_def, hU, hV]; norm_num)
  refine ⟨hcd, ?_, ?_, ?_, ?_⟩ <;> [rw [pcaRootLower_def, hcd]; rw [pcaRootLower_def, hcd];
    rw [pcaRootUpper_def, hcd]; rw [pcaRootUpper_def, hcd]] <;> linarith

private theorem errata3_bounds_12 :
    -2 ≤ pcaRootLower (errata3Flights 1) (errata3Flights 2) errataBufferH ∧
      pcaRootUpper (errata3Flights 1) (errata3Flights 2) errataBufferH ≤ 6 / 5 := by
  obtain ⟨hV, hc, hcd, hU⟩ := pca_pair_calc (errata3Flights 1) (errata3Flights 2)
    errata3_1 errata3_2 (c := 5 / 16) (cd := 0) (u2 := 1 / 16)
  have hhi := pcaHalfWidth_le_of_sq_le (h := errataBufferH) (w := 6 / 5) hc
    (by rw [errataBufferH_def]; norm_num) (by norm_num)
    (by rw [errataBufferH_def, hU, hV]; norm_num)
  refine ⟨?_, ?_⟩ <;> [rw [pcaRootLower_def, hcd]; rw [pcaRootUpper_def, hcd]] <;> linarith

private theorem pcaMultiAgentSchedule_errata3Flights_one {tFinal : ℝ} (ht : 30 ≤ tFinal) :
    pcaMultiAgentSchedule errata3Flights errataBufferH tFinal 1 =
      pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH := by
  have ⟨_, h12_lt, hupp_lt, hlow⟩ := errata3_bounds_01
  have hT0 : pcaMultiAgentSchedule errata3Flights errataBufferH tFinal 0 = 0 :=
    pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal (by norm_num) (by linarith)
  have hHorizon : agentFeasibleHorizon errata3Flights errataBufferH tFinal
        (pcaMultiAgentSchedule errata3Flights errataBufferH tFinal) 1 =
      Set.Icc 0 tFinal \ Set.Ioo (pcaRootLower (errata3Flights 0) (errata3Flights 1) errataBufferH)
        (pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH) := by
    ext t; rw [mem_agentFeasibleHorizon_iff, Set.mem_sdiff]
    refine and_congr_right fun _ ↦ ⟨fun hnot ↦ ?_, fun hnot i hi ↦ ?_⟩
    · have h0 := hnot 0 (by decide)
      rwa [mem_shiftedConflictInterval_iff, hT0, zero_add, zero_add] at h0
    · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0; rwa [mem_shiftedConflictInterval_iff, hT0, zero_add, zero_add]
  have hMem : pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH ∈
      Set.Icc 0 tFinal \ Set.Ioo (pcaRootLower (errata3Flights 0) (errata3Flights 1) errataBufferH)
        (pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH) :=
    ⟨⟨by linarith, by linarith⟩, fun hlt ↦ lt_irrefl _ hlt.2⟩
  rw [pcaMultiAgentSchedule_apply, hHorizon]
  refine le_antisymm (csInf_le (bddBelow_Icc.mono Set.sdiff_subset) hMem)
    (le_csInf ⟨_, hMem⟩ fun t ⟨⟨ht0, _⟩, hnot⟩ ↦ ?_)
  by_contra hlt; push Not at hlt; exact hnot ⟨by linarith, hlt⟩

/-- For every horizon `tFinal ≥ 30` at buffer `3 / 2`, sequential PCA schedules the third flight of
`errata3Flights` at departure time `0`. -/
theorem pcaMultiAgentSchedule_errata3Flights_two {tFinal : ℝ} (ht : 30 ≤ tFinal) :
    pcaMultiAgentSchedule errata3Flights errataBufferH tFinal 2 = 0 := by
  have hT0 : pcaMultiAgentSchedule errata3Flights errataBufferH tFinal 0 = 0 :=
    pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal (by norm_num) (by linarith)
  have hT1 := pcaMultiAgentSchedule_errata3Flights_one ht
  have ⟨_, hlow02, _, _, _⟩ := errata3_bounds_02
  have ⟨hlow12, _⟩ := errata3_bounds_12
  have ⟨_, h12_lt_upp, _, _⟩ := errata3_bounds_01
  have hMem0 : (0 : ℝ) ∈ agentFeasibleHorizon errata3Flights errataBufferH tFinal
      (pcaMultiAgentSchedule errata3Flights errataBufferH tFinal) 2 := by
    rw [mem_agentFeasibleHorizon_iff]
    refine ⟨⟨le_rfl, by linarith⟩, fun i hi ↦ ?_⟩
    rw [mem_shiftedConflictInterval_iff]
    by_cases hi0 : i = 0
    · subst hi0; intro ⟨hlt, _⟩; rw [hT0, zero_add] at hlt; linarith
    · have hi1 : i = 1 := Fin.ext (by have hlt : i.1 < 2 := hi; omega)
      subst hi1; intro ⟨hlt, _⟩; rw [hT1] at hlt; linarith
  rw [pcaMultiAgentSchedule_apply]
  exact le_antisymm (csInf_le (isCompact_agentFeasibleHorizon _ _ _ _ _).bddBelow hMem0)
    (le_csInf ⟨0, hMem0⟩ fun t ht' ↦ ((mem_agentFeasibleHorizon_iff _ _ _ _ _ _).mp ht').1.1)

/-- At mission-completion horizon `tFinal = 30`, all three flights of `errata3Flights` complete
their boundary-to-boundary transits by time `30` (`T_i + d_i ≤ 30`). -/
theorem errata3Flights_scheduled_arrivals_le_thirty :
    pcaMultiAgentSchedule errata3Flights errataBufferH 30 0 + 25 ≤ 30 ∧
      pcaMultiAgentSchedule errata3Flights errataBufferH 30 1 + 16 ≤ 30 ∧
      pcaMultiAgentSchedule errata3Flights errataBufferH 30 2 + 16 ≤ 30 := by
  have hT0 : pcaMultiAgentSchedule errata3Flights errataBufferH 30 0 = 0 :=
    pcaMultiAgentSchedule_zero errata3Flights errataBufferH 30 (by norm_num) (by norm_num)
  have hT1 := pcaMultiAgentSchedule_errata3Flights_one (le_refl 30)
  have hT2 := pcaMultiAgentSchedule_errata3Flights_two (le_refl 30)
  have ⟨_, _, hupp_lt, _⟩ := errata3_bounds_01
  refine ⟨by rw [hT0]; norm_num, by rw [hT1]; linarith, by rw [hT2]; norm_num⟩

/-- At valid mission-completion horizon `30` and buffer `3 / 2`,
`pcaMultiAgentSchedule errata3Flights errataBufferH 30` lies in
`feasibleSchedules errata3Flights errataBufferH 30`. -/
theorem pcaMultiAgentSchedule_errata3Flights_mem_feasibleSchedules :
    pcaMultiAgentSchedule errata3Flights errataBufferH 30 ∈
      feasibleSchedules errata3Flights errataBufferH 30 := by
  have hT0 : pcaMultiAgentSchedule errata3Flights errataBufferH 30 0 = 0 :=
    pcaMultiAgentSchedule_zero errata3Flights errataBufferH 30 (by norm_num) (by norm_num)
  have hT1 := pcaMultiAgentSchedule_errata3Flights_one (le_refl 30)
  have hT2 := pcaMultiAgentSchedule_errata3Flights_two (le_refl 30)
  have ⟨_, h12_lt_upp, hupp_lt, _⟩ := errata3_bounds_01
  have ⟨_, hlow02, _, _, _⟩ := errata3_bounds_02
  have ⟨hlow12, _⟩ := errata3_bounds_12
  have hCross := errata3Flights_intended_domain.2.2.2.2
  have hh : 0 < errataBufferH := by rw [errataBufferH_def]; norm_num
  rw [mem_feasibleSchedules_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases h3 with rfl | rfl | rfl
    · rw [hT0]; exact ⟨le_rfl, by norm_num⟩
    · rw [hT1]; exact ⟨by linarith, by linarith⟩
    · rw [hT2]; exact ⟨le_rfl, by norm_num⟩
  · rw [isMultiAgentConflictFree_iff_lt]; intro i j hij
    rw [← notMem_shiftedConflictInterval_iff (hCross i j hij.ne) hh,
      mem_shiftedConflictInterval_iff]
    have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> decide
    rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
      try exact absurd hij (by decide)
    · rw [hT0, hT1, zero_add]; intro ⟨_, hlt⟩; linarith
    · rw [hT0, hT2, zero_add]; intro ⟨hlt, _⟩; linarith
    · rw [hT1, hT2]; intro ⟨hlt, _⟩; linarith

/-- For every horizon `tFinal ≥ 30` (including any overestimated `tFinal` above
`sufficientHorizon errata3Flights errataBufferH`), every candidate time in the un-reset
`persistentHorizon` at the third agent strictly exceeds `34`, missing the conflict-free departure
time `0`. -/
theorem persistentHorizon_errata3Flights_two_gt_thirtyFour {tFinal t : ℝ} (ht : 30 ≤ tFinal)
    (hmem : t ∈ persistentHorizon errata3Flights errataBufferH tFinal
      (pcaMultiAgentSchedule errata3Flights errataBufferH tFinal) 2) :
    34 < t := by
  have hT0 : pcaMultiAgentSchedule errata3Flights errataBufferH tFinal 0 = 0 :=
    pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal (by norm_num) (by linarith)
  have ⟨_, h12_lt_upp, _, hlow01⟩ := errata3_bounds_01
  have ⟨_, _, hlow02_lt, hupp02_gt, _⟩ := errata3_bounds_02
  rw [mem_persistentHorizon_iff] at hmem
  rcases hmem with ⟨⟨ht0, _⟩, hforbid⟩
  have hnot01 := hforbid 1 (by decide) 0 (by decide)
  have hnot02 := hforbid 2 (by decide) 0 (by decide)
  rw [mem_shiftedConflictInterval_iff, hT0, zero_add, zero_add] at hnot01 hnot02
  push Not at hnot01 hnot02
  have ht1 : pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH ≤ t :=
    hnot01 (by linarith)
  have ht2 : pcaRootUpper (errata3Flights 0) (errata3Flights 2) errataBufferH ≤ t :=
    hnot02 (by linarith)
  linarith

/-- At mission-completion horizon `30` and buffer `3 / 2`, the un-reset `persistentHorizon` at the
third agent (`j = 2`) is empty. -/
theorem persistentHorizon_errata3Flights_two_eq_empty :
    persistentHorizon errata3Flights errataBufferH 30
      (pcaMultiAgentSchedule errata3Flights errataBufferH 30) 2 = ∅ := by
  ext t; simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hgt := persistentHorizon_errata3Flights_two_gt_thirtyFour (le_refl 30) hmem
  have hle := ((mem_persistentHorizon_iff _ _ _ _ _ _).mp hmem).1.2
  linarith

private theorem persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq (tFinal : ℝ) :
    persistentHorizon errata3Flights errataBufferH tFinal
        (printedAlg1Schedule errata3Flights errataBufferH tFinal) 2 =
      persistentHorizon errata3Flights errataBufferH tFinal
        (pcaMultiAgentSchedule errata3Flights errataBufferH tFinal) 2 := by
  refine persistentHorizon_congr errata3Flights errataBufferH tFinal fun i hi ↦ ?_
  have hlt : i.1 < 2 := hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp h0)
    subst hi0
    exact printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal
      (by norm_num)
  · have hi1 : i = 1 := Fin.ext h1
    subst hi1
    exact printedAlg1Schedule_eq_pcaMultiAgentSchedule_one errata3Flights errataBufferH tFinal
      (by norm_num)

/-- At mission-completion horizon `30` and buffer `3 / 2`, the literal un-reset Algorithm 1
`persistentHorizon` along `printedAlg1Schedule` at the third agent (`j = 2`) is empty. -/
theorem persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq_empty :
    persistentHorizon errata3Flights errataBufferH 30
      (printedAlg1Schedule errata3Flights errataBufferH 30) 2 = ∅ := by
  rw [persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq]
  exact persistentHorizon_errata3Flights_two_eq_empty

private theorem isCompact_persistentHorizon {N : ℕ} (F : Fin N → Flight2D) (h tFinal : ℝ)
    (T : Fin N → ℝ) (j : Fin N) : IsCompact (persistentHorizon F h tFinal T j) := by
  rw [persistentHorizon_def]
  exact isCompact_Icc.diff
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_Ioo)

/-- For every overestimated horizon `tFinal ≥ 36`, literal un-reset Algorithm 1
(`printedAlg1Schedule`) assigns to the third flight of `errata3Flights` a departure time strictly
exceeding `34`. -/
theorem printedAlg1Schedule_errata3Flights_two_gt_thirtyFour {tFinal : ℝ} (ht : 36 ≤ tFinal) :
    34 < printedAlg1Schedule errata3Flights errataBufferH tFinal 2 := by
  have ht30 : (30 : ℝ) ≤ tFinal := by linarith
  have hT0 : printedAlg1Schedule errata3Flights errataBufferH tFinal 0 = 0 := by
    calc
      printedAlg1Schedule errata3Flights errataBufferH tFinal (0 : Fin 3) =
          pcaMultiAgentSchedule errata3Flights errataBufferH tFinal (0 : Fin 3) :=
        printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal
          (by norm_num)
      _ = 0 :=
        pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal (by norm_num) (by linarith)
  have hT1 : printedAlg1Schedule errata3Flights errataBufferH tFinal 1 =
      pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH := by
    calc
      printedAlg1Schedule errata3Flights errataBufferH tFinal (1 : Fin 3) =
          pcaMultiAgentSchedule errata3Flights errataBufferH tFinal (1 : Fin 3) :=
        printedAlg1Schedule_eq_pcaMultiAgentSchedule_one errata3Flights errataBufferH tFinal
          (by norm_num)
      _ = pcaRootUpper (errata3Flights 0) (errata3Flights 1) errataBufferH :=
        pcaMultiAgentSchedule_errata3Flights_one ht30
  have ⟨_, _, hupp01_lt, _⟩ := errata3_bounds_01
  have ⟨_, _, _, _, hupp02_lt⟩ := errata3_bounds_02
  have ⟨_, hupp12_le⟩ := errata3_bounds_12
  have hMem36 : (36 : ℝ) ∈ persistentHorizon errata3Flights errataBufferH tFinal
      (printedAlg1Schedule errata3Flights errataBufferH tFinal) 2 := by
    rw [mem_persistentHorizon_iff]
    refine ⟨⟨by norm_num, ht⟩, fun k hkj i hik ↦ ?_⟩
    rw [mem_shiftedConflictInterval_iff]; push Not; intro _
    have hk_le : k.1 ≤ 2 := hkj
    have hi_lt : i.1 < k.1 := hik
    have hcases : (i = 0 ∧ k = 1) ∨ (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 2) := by
      have hi_le : i.1 ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi_le with hi0 | hi1
      · have hk_cases : k.1 = 1 ∨ k.1 = 2 := by omega
        rcases hk_cases with hk1 | hk2
        · exact Or.inl ⟨Fin.ext hi0, Fin.ext hk1⟩
        · exact Or.inr (Or.inl ⟨Fin.ext hi0, Fin.ext hk2⟩)
      · have hk2 : k.1 = 2 := by omega
        exact Or.inr (Or.inr ⟨Fin.ext hi1, Fin.ext hk2⟩)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hT0, zero_add]; linarith
    · rw [hT0, zero_add]; linarith
    · rw [hT1]; linarith
  have hCompact := isCompact_persistentHorizon errata3Flights errataBufferH tFinal
    (printedAlg1Schedule errata3Flights errataBufferH tFinal) 2
  have hInfMem : printedAlg1Schedule errata3Flights errataBufferH tFinal 2 ∈
      persistentHorizon errata3Flights errataBufferH tFinal
        (printedAlg1Schedule errata3Flights errataBufferH tFinal) 2 := by
    rw [printedAlg1Schedule_apply]
    exact hCompact.isClosed.csInf_mem ⟨36, hMem36⟩ hCompact.bddBelow
  rw [persistentHorizon_printedAlg1Schedule_errata3Flights_two_eq] at hInfMem
  exact persistentHorizon_errata3Flights_two_gt_thirtyFour ht30 hInfMem

/-- For every overestimated horizon `tFinal ≥ 36`, literal un-reset Algorithm 1
(`printedAlg1Schedule`) incurs strictly more than `34` seconds of extra total delay on
`errata3Flights` compared to per-agent horizon resets (`pcaMultiAgentSchedule`). -/
theorem totalDelay_pcaMultiAgentSchedule_add_thirtyFour_lt_printedAlg1Schedule {tFinal : ℝ}
    (ht : 36 ≤ tFinal) :
    totalDelay (pcaMultiAgentSchedule errata3Flights errataBufferH tFinal) + 34 <
      totalDelay (printedAlg1Schedule errata3Flights errataBufferH tFinal) := by
  have ht30 : (30 : ℝ) ≤ tFinal := by linarith
  have h0 := printedAlg1Schedule_eq_pcaMultiAgentSchedule_zero errata3Flights errataBufferH tFinal
    (by norm_num)
  have h1 := printedAlg1Schedule_eq_pcaMultiAgentSchedule_one errata3Flights errataBufferH tFinal
    (by norm_num)
  have h2_pca := pcaMultiAgentSchedule_errata3Flights_two ht30
  have h2_alg := printedAlg1Schedule_errata3Flights_two_gt_thirtyFour ht
  change printedAlg1Schedule errata3Flights errataBufferH tFinal (0 : Fin 3) =
    pcaMultiAgentSchedule errata3Flights errataBufferH tFinal (0 : Fin 3) at h0
  change printedAlg1Schedule errata3Flights errataBufferH tFinal (1 : Fin 3) =
    pcaMultiAgentSchedule errata3Flights errataBufferH tFinal (1 : Fin 3) at h1
  rw [totalDelay_def, totalDelay_def, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

end Papers.arxiv_2511_11854
