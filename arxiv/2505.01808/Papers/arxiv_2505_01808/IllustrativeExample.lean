module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Vassos, Richard Lusby, Pierre Pinson,
   "Integrated optimization of operations and capacity planning under uncertainty for drayage
   procurement in container logistics", arXiv:2505.01808 (v1), https://arxiv.org/abs/2505.01808v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_01808.CapacityOptimization
public import Papers.arxiv_2505_01808.DynamicProgramming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative 4-Period Drayage Procurement Example and Global Optimality

This module formalizes the 4-period, single-lane, two-carrier illustrative instance from
Section 5.2 (Table 1 and Table 2) on the genuine `State (Fin 1) (Fin 1)`, `FlowRealization`,
`standardHoldingCost`, `minExecutionCost`, `immediateCost`, `linearReservationCost`, `nextState`,
`DrayageScenario`, `multistageOptimalValue`, `strategicCapacityObjective`, and
`maxInitStateObjective` definitions, and establishes exact global continuous optimality certificates
via LP duality across all real initial states, real action trajectories, and nonnegative capacity
schedules.

## Main declarations

- **Instance parameters, distributions, and scenario data**:
  `DrayageProcurement.illustrativeLanes`, `DrayageProcurement.illustrativeFlows`,
  `DrayageProcurement.illustrativeSpotCost`, `DrayageProcurement.illustrativeExecCost`,
  `DrayageProcurement.illustrativeResCost`, `DrayageProcurement.illustrativeInitCap`,
  `DrayageProcurement.illustrativeOptCap`, `DrayageProcurement.illustrativeOptCapAlt`,
  `DrayageProcurement.illustrativeContract`,
  `DrayageProcurement.illustrativeContract_completeCover`,
  `DrayageProcurement.illustrativeInflowProb`, `DrayageProcurement.illustrativeOutflowProb`,
  `DrayageProcurement.illustrativeSpotCostProb`, and their probability normalization theorems.
- **Trajectory dynamics, feasibility, and operational/total cost**:
  `DrayageProcurement.illustrativeTrajectoryStates`,
  `DrayageProcurement.IsFeasibleIllustrativePlan`,
  `DrayageProcurement.exists_feasibleAllocation_of_illustrativePlan`,
  `DrayageProcurement.illustrativeOpCost`, `DrayageProcurement.illustrativeTotalCost`,
  and the finite-horizon MDP trajectory correspondence `DrayageProcurement.illustrativeActionMDP`
  and `DrayageProcurement.illustrativeActionMDP_policyValue_eq_neg_opCost`.
- **Exact optimality for the initial capacity arrangement `x^0` (Table 1)**:
  - Section 5.2.2 (`wStrat = 2.94`): `DrayageProcurement.linearReservationCost_illustrativeInitCap`,
    `DrayageProcurement.illustrative_x0_cap_witness_feasible`,
    `DrayageProcurement.illustrative_x0_cap_witness_opCost`,
    `DrayageProcurement.illustrative_x0_cap_witness_totalCost`,
    `DrayageProcurement.illustrative_x0_cap_opCost_ge`,
    `DrayageProcurement.illustrative_x0_cap_totalCost_ge`.
  - Section 5.2.1 (`wStrat = 14.7`): `DrayageProcurement.illustrative_x0_op_witness_opCost`,
    `DrayageProcurement.illustrative_x0_op_opCost_ge`, and the initial-state discrepancy theorem
    `DrayageProcurement.erratum_illustrative_init_state_ne_zero_eight`.
- **Global capacity optimality and non-uniqueness for `x^*` (Table 2)**:
  `DrayageProcurement.linearReservationCost_illustrativeOptCap`,
  `DrayageProcurement.illustrative_xStar_witness_feasible`,
  `DrayageProcurement.illustrative_xStar_witness_opCost`,
  `DrayageProcurement.illustrative_xStar_witness_totalCost`,
  `DrayageProcurement.illustrative_xStar_cost_per_teu`,
  `DrayageProcurement.illustrative_cost_reduction_bounds`,
  `DrayageProcurement.illustrative_xStar_globally_optimal`, and
  `DrayageProcurement.illustrative_xStar_not_unique`.
- **Terminal-value negative-part sign note**:
  `DrayageProcurement.erratum_terminal_negPart_sign`.
- **Multistage program and capacity objective bridge**:
  `DrayageProcurement.illustrativeScenario`, `DrayageProcurement.illustrativeOptAllocs`,
  `DrayageProcurement.illustrative_multistage_to_plan`,
  `DrayageProcurement.illustrative_strategicCapacityObjective_le`,
  `DrayageProcurement.illustrative_maxInitStateObjective_le`, and
  `DrayageProcurement.illustrative_maxInitStateObjective_eq_opt`.

## Source correspondence

Formalizes Section 5.2 (`\label{tab:testinstance}`, lines 463–563) of `draft.tex`
(`arXiv:2505.01808v1`).

## Formalization Notes

1. **Initial state maximizing $V_1^*(s_1, x^0)$ in Section 5.2.1 (lines 497 vs. 508)**:
   Line 497 states that at time point 1 the maximum value occurs at $(0, 6)$, whereas line 508
   writes $s_1^* \doteq \arg\max\{V_1^*(s_1, x^0) : s_1 \in \mathcal{S}\} = (0, 8)$. For the
   Table 1 capacity arrangement $x^0$ and strategic cost $w_{1,2}^1 = 14.7$, the exact minimum
   operational cost over all feasible initial states and continuous actions is $537.5$ (attained
   at $s_1 = (0, 6)$ with $a = (4, 6, 6, 0)$), whereas every feasible plan starting from
   $s_1 = (0, 8)$ has operational cost at least $584.2 > 537.5$
   (`DrayageProcurement.erratum_illustrative_init_state_ne_zero_eight`).
2. **Terminal-value negative-part sign convention (line 475)**:
   Line 475 defines $V_5(s_5) = -\alpha^\top (s_{1,5}, s_{2,5}^+, s_{2,5}^-)$ with
   $s_\bullet^- = \min(s_\bullet, 0)$ rather than $s_\bullet^- = -\min(s_\bullet, 0)$. For a
   backorder state $s_5 = (0, -10)$, substituting $\min(-10, 0) = -10$ produces $+240$ (rewarding
   backorders) rather than the penalty $-240$ required by Section 4.1 and consistent with the
   reported values $557.2$ and $439.2$ (`DrayageProcurement.erratum_terminal_negPart_sign`).
3. **Global optimality and non-uniqueness of $x^*$ (line 523)**:
   Line 523 notes that further investigation is needed to establish whether the Table 2 strategy
   $x^*$ is optimal. `DrayageProcurement.illustrative_xStar_globally_optimal` proves via an exact
   dual certificate that $439.2$ is the exact global continuous minimum over all nonnegative
   capacity schedules $x \ge 0$, all real initial states, and all real actions; moreover,
   `DrayageProcurement.illustrative_xStar_not_unique` proves that $x^*$ is not unique, since
   increasing the free spot-carrier capacity also attains $439.2$.
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### 1. Section 5.2 instance data and exogenous marginal distributions -/

/-- Lane coverage for the single-lane, two-carrier illustrative instance: both carrier `0`
(strategic) and carrier `1` (spot) serve the sole lane `(0, 0)`. -/
def illustrativeLanes : Fin 2 → Finset (Fin 1 × Fin 1) :=
  fun _ ↦ {(0, 0)}

theorem illustrativeLanes_def (k : Fin 2) :
    illustrativeLanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)) :=
  rfl

/-- Entry holding cost `CW₁ = 15` (\$/TEU) in the illustrative example. -/
def illustrativeEntryHoldingCost : ℝ := 15

/-- Exit holding cost `CD₂ = 12` (\$/TEU) in the illustrative example. -/
def illustrativeExitHoldingCost : ℝ := 12

/-- Exit backorder cost `CB₂ = 24` (\$/TEU) in the illustrative example. -/
def illustrativeBackorderCost : ℝ := 24

/-- Entry storage upper bound `S̄₁ = 10` (TEU). -/
def illustrativeEntryCap : ℝ := 10

/-- Exit storage upper bound `S̄₂ = 10` (TEU). -/
def illustrativeExitUpper : ℝ := 10

/-- Exit backorder lower-bound magnitude `S̲₂ = 10` (TEU). -/
def illustrativeExitLower : ℝ := 10

/-- Maximum per-period drayage volume `10` (TEU). -/
def illustrativeMaxVol : ℝ := 10

/-- Exogenous inflow realization `q_{1,t} = (8, 8, 0, 0)` from Table 1. -/
def illustrativeInflow : Fin 4 → ℝ := ![8, 8, 0, 0]

/-- Exogenous outflow realization `d_{2,t} = (8, 8, 8, 0)` from Table 1. -/
def illustrativeOutflow : Fin 4 → ℝ := ![8, 8, 8, 0]

/-- Table 1 container flow realization `Z_t = (Q_t, D_t)` over the 4-period horizon. -/
def illustrativeFlows : Fin 4 → FlowRealization (Fin 1) (Fin 1) :=
  fun t ↦ ⟨fun _ ↦ illustrativeInflow t, fun _ ↦ illustrativeOutflow t⟩

/-- Table 1 spot-carrier execution cost realization `w_{1,2,t}^2 = (7, 22, 7, 22)` (\$/TEU). -/
def illustrativeSpotCost : Fin 4 → ℝ := ![7, 22, 7, 22]

/-- Strategic carrier execution cost `w_{1,2}^1 = 14.7` (\$/TEU) in Section 5.2.1. -/
noncomputable def illustrativeStratExecCostOp : ℝ := 147 / 10

/-- Strategic carrier execution cost `w_{1,2}^1 = 2.94` (\$/TEU) in Section 5.2.2. -/
noncomputable def illustrativeStratExecCostCap : ℝ := 294 / 100

/-- Period-`t` lane execution cost matrix `(k, (0, 0)) ↦ w_{1,2,t}^k` with strategic unit cost
`wStrat` on carrier `0` and Table 1 spot cost `illustrativeSpotCost t` on carrier `1`. -/
def illustrativeExecCost (wStrat : ℝ) (t : Fin 4) : Fin 2 → Fin 1 × Fin 1 → ℝ :=
  fun k _ ↦ if k = 0 then wStrat else illustrativeSpotCost t

/-- Capacity reservation unit costs `v_t^k` from Section 5.2.2:
`v^0 = (8.52, 4.46, 4.25, 9.70)` (\$/TEU) for the strategic carrier and `0` for the spot carrier. -/
noncomputable def illustrativeResCost : Fin 2 → Fin 4 → ℝ
  | 0 => ![852 / 100, 446 / 100, 425 / 100, 970 / 100]
  | 1 => ![0, 0, 0, 0]

/-- Table 1 initial capacity arrangement `x^0`: `x^{0,0} = (4, 3, 2, 4)` and
`x^{0,1} = (4, 4, 4, 4)`. -/
def illustrativeInitCap : Fin 2 → Fin 4 → ℝ
  | 0 => ![4, 3, 2, 4]
  | 1 => ![4, 4, 4, 4]

/-- Table 2 optimized capacity arrangement `x^*`: `x^{*,0} = (0, 8, 0, 0)` and
`x^{*,1} = (4, 4, 8, 4)`. -/
def illustrativeOptCap : Fin 2 → Fin 4 → ℝ
  | 0 => ![0, 8, 0, 0]
  | 1 => ![4, 4, 8, 4]

/-- Alternative globally optimal capacity arrangement differing from `illustrativeOptCap` on the
free spot carrier: `x^{alt,0} = (0, 8, 0, 0)` and `x^{alt,1} = (10, 10, 10, 10)`. -/
def illustrativeOptCapAlt : Fin 2 → Fin 4 → ℝ
  | 0 => ![0, 8, 0, 0]
  | 1 => ![10, 10, 10, 10]

/-- Portfolio contract representing the Section 5.2 two-carrier illustrative instance with strategic
execution rate `wStrat`. -/
noncomputable def illustrativeContract (wStrat : ℝ) :
    PortfolioContract (Fin 1) (Fin 1) (Fin 2) 4 where
  lanes := illustrativeLanes
  isSpot k := k = 1
  premium k t x := illustrativeResCost k t * x
  execCost k t p := illustrativeExecCost wStrat t k p

/-- The Section 5.2 portfolio contract satisfies complete lane coverage. -/
theorem illustrativeContract_completeCover (wStrat : ℝ) :
    IsCompleteCover (illustrativeContract wStrat) := by
  rw [isCompleteCover_iff]
  intro ⟨i, j⟩
  refine ⟨0, ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact Finset.mem_singleton_self (0, 0)

/-- Marginal probability mass function of inflow `Q_{1,t}` on support `{0, 4, 8}`:
`(0.4, 0.3, 0.3)`. -/
noncomputable def illustrativeInflowProb : Fin 3 → ℝ := ![4 / 10, 3 / 10, 3 / 10]

/-- Marginal probability mass function of outflow `D_{2,t}` on support `{0, 4, 8}`:
`(0.25, 0.25, 0.5)`. -/
noncomputable def illustrativeOutflowProb : Fin 3 → ℝ := ![25 / 100, 25 / 100, 50 / 100]

/-- Marginal probability mass function of spot cost `W_{1,2,t}^2` on support `{7, 22}`:
`(0.4, 0.6)`. -/
noncomputable def illustrativeSpotCostProb : Fin 2 → ℝ := ![4 / 10, 6 / 10]

/-- Every entry of `illustrativeInflowProb` is nonnegative. -/
theorem illustrativeInflowProb_nonneg (i : Fin 3) : 0 ≤ illustrativeInflowProb i := by
  fin_cases i <;> norm_num [illustrativeInflowProb]

/-- The inflow marginal probabilities sum to `1`. -/
theorem illustrativeInflowProb_sum : ∑ i : Fin 3, illustrativeInflowProb i = 1 := by
  rw [Fin.sum_univ_three]; norm_num [illustrativeInflowProb]

/-- Every entry of `illustrativeOutflowProb` is nonnegative. -/
theorem illustrativeOutflowProb_nonneg (i : Fin 3) : 0 ≤ illustrativeOutflowProb i := by
  fin_cases i <;> norm_num [illustrativeOutflowProb]

/-- The outflow marginal probabilities sum to `1`. -/
theorem illustrativeOutflowProb_sum : ∑ i : Fin 3, illustrativeOutflowProb i = 1 := by
  rw [Fin.sum_univ_three]; norm_num [illustrativeOutflowProb]

/-- Every entry of `illustrativeSpotCostProb` is nonnegative. -/
theorem illustrativeSpotCostProb_nonneg (i : Fin 2) : 0 ≤ illustrativeSpotCostProb i := by
  fin_cases i <;> norm_num [illustrativeSpotCostProb]

/-- The spot-cost marginal probabilities sum to `1`. -/
theorem illustrativeSpotCostProb_sum : ∑ i : Fin 2, illustrativeSpotCostProb i = 1 := by
  rw [Fin.sum_univ_two]; norm_num [illustrativeSpotCostProb]

/-! ### 2. Continuous-action trajectory dynamics, feasibility, and exact cost -/

/-- State trajectory `r ↦ S_{r+1}` generated from initial state `s₁` by actions `a : Fin 4 → ℝ`
and Table 1 exogenous flows `illustrativeFlows`, iterating the paper's `nextState` dynamics. -/
def illustrativeTrajectoryStates (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    Fin 5 → State (Fin 1) (Fin 1) :=
  Fin.induction s₁ fun t prev ↦ nextState prev (fun _ ↦ a t) (illustrativeFlows t)

@[simp]
theorem illustrativeTrajectoryStates_zero (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    illustrativeTrajectoryStates s₁ a 0 = s₁ :=
  Fin.induction_zero _ _

@[simp]
theorem illustrativeTrajectoryStates_succ (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ)
    (t : Fin 4) :
    illustrativeTrajectoryStates s₁ a t.succ =
      nextState (illustrativeTrajectoryStates s₁ a t.castSucc) (fun _ ↦ a t)
        (illustrativeFlows t) :=
  Fin.induction_succ _ _ t

/-- Feasibility of an initial state `s₁` and continuous 4-period drayage plan `a : Fin 4 → ℝ`
under capacity schedule `x : Fin 2 → Fin 4 → ℝ`:
1. At each period `t`, `0 ≤ a t ≤ 10`, `a t ≤ x 0 t + x 1 t`,
   `a t ≤ S_{1,t} + q_{1,t}`, and `a t ≤ 10 - S_{2,t}`.
2. At every time point `r ∈ {0, 1, 2, 3, 4}`, entry stock lies in `[0, 10]` and exit stock lies
   in `[-10, 10]`. -/
def IsFeasibleIllustrativePlan (x : Fin 2 → Fin 4 → ℝ) (s₁ : State (Fin 1) (Fin 1))
    (a : Fin 4 → ℝ) : Prop :=
  let traj := illustrativeTrajectoryStates s₁ a
  (∀ t : Fin 4,
    0 ≤ a t ∧ a t ≤ illustrativeMaxVol ∧ a t ≤ x 0 t + x 1 t ∧
      a t ≤ (traj t.castSucc).entry 0 + (illustrativeFlows t).inflow 0 ∧
      a t ≤ illustrativeExitUpper - (traj t.castSucc).exit 0) ∧
    (∀ r : Fin 5,
      0 ≤ (traj r).entry 0 ∧ (traj r).entry 0 ≤ illustrativeEntryCap ∧
        -illustrativeExitLower ≤ (traj r).exit 0 ∧ (traj r).exit 0 ≤ illustrativeExitUpper)

theorem isFeasibleIllustrativePlan_def (x : Fin 2 → Fin 4 → ℝ) (s₁ : State (Fin 1) (Fin 1))
    (a : Fin 4 → ℝ) :
    IsFeasibleIllustrativePlan x s₁ a =
      ((∀ t : Fin 4,
        0 ≤ a t ∧ a t ≤ illustrativeMaxVol ∧ a t ≤ x 0 t + x 1 t ∧
          a t ≤ (illustrativeTrajectoryStates s₁ a t.castSucc).entry 0 +
            (illustrativeFlows t).inflow 0 ∧
          a t ≤ illustrativeExitUpper -
            (illustrativeTrajectoryStates s₁ a t.castSucc).exit 0) ∧
        (∀ r : Fin 5,
          0 ≤ (illustrativeTrajectoryStates s₁ a r).entry 0 ∧
            (illustrativeTrajectoryStates s₁ a r).entry 0 ≤ illustrativeEntryCap ∧
            -illustrativeExitLower ≤ (illustrativeTrajectoryStates s₁ a r).exit 0 ∧
            (illustrativeTrajectoryStates s₁ a r).exit 0 ≤ illustrativeExitUpper)) :=
  rfl

/-- Bridge lemma: under nonnegative carrier capacities `0 ≤ x k t`, every period `t` of a feasible
illustrative plan admits a genuine carrier-lane allocation satisfying `IsFeasibleAllocation`. -/
theorem exists_feasibleAllocation_of_illustrativePlan {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ}
    (hx : ∀ k t, 0 ≤ x k t) (hfeas : IsFeasibleIllustrativePlan x s₁ a) (t : Fin 4) :
    ∃ alloc : Fin 2 → Fin 1 × Fin 1 → ℝ,
      IsFeasibleAllocation illustrativeLanes (fun k ↦ x k t)
        (illustrativeTrajectoryStates s₁ a t.castSucc) (illustrativeFlows t).inflow
        (fun _ ↦ illustrativeExitUpper) (a t) alloc := by
  have ht := hfeas.1 t
  refine ⟨fun k _ ↦ if k = 0 then min (a t) (x 0 t) else a t - min (a t) (x 0 t), ?_⟩
  rw [isFeasibleAllocation_iff_ite]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, illustrativeLanes_def, illustrativeLanes_def, Finset.sum_singleton,
      Finset.sum_singleton]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, add_sub_cancel]
  · intro k
    fin_cases k
    · dsimp
      rw [illustrativeLanes_def, Finset.sum_singleton]
      exact min_le_right (a t) (x 0 t)
    · dsimp
      rw [illustrativeLanes_def, Finset.sum_singleton]
      have hmin : a t - x 1 t ≤ min (a t) (x 0 t) := le_min (by linarith [hx 1 t]) (by linarith)
      linarith
  · intro i
    rw [Subsingleton.elim i 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, illustrativeLanes_def, Finset.mem_singleton,
      ↓reduceIte, one_ne_zero]
    linarith [ht.2.2.2.1]
  · intro j
    rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, illustrativeLanes_def, Finset.mem_singleton,
      ↓reduceIte, one_ne_zero]
    linarith [ht.2.2.2.2]
  · intro k p _
    fin_cases k
    · change 0 ≤ min (a t) (x 0 t)
      exact le_min ht.1 (hx 0 t)
    · change 0 ≤ a t - min (a t) (x 0 t)
      exact sub_nonneg.mpr (min_le_left (a t) (x 0 t))

/-- Total 4-period operational cost (sum of stagewise `immediateCost` plus terminal
`standardHoldingCost` at `S_5`) along the trajectory generated by `(s₁, a)` under capacity
schedule `x` and strategic execution cost `wStrat`. -/
noncomputable def illustrativeOpCost (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) : ℝ :=
  let traj := illustrativeTrajectoryStates s₁ a
  (∑ t : Fin 4,
    immediateCost (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
      (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost)
      illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t)
      (traj t.castSucc) (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) (a t)) +
    standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
      (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost)
      (traj (Fin.last 4))

theorem illustrativeOpCost_def (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    illustrativeOpCost wStrat x s₁ a =
      (∑ t : Fin 4,
        immediateCost (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
          (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost)
          illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t)
          (illustrativeTrajectoryStates s₁ a t.castSucc) (illustrativeFlows t).inflow
          (fun _ ↦ illustrativeExitUpper) (a t)) +
        standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
          (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost)
          (illustrativeTrajectoryStates s₁ a (Fin.last 4)) :=
  rfl

/-- Total integrated cost combining 4-period operational cost `illustrativeOpCost` with linear
capacity reservation cost `linearReservationCost illustrativeResCost x`. -/
noncomputable def illustrativeTotalCost (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) : ℝ :=
  illustrativeOpCost wStrat x s₁ a + linearReservationCost illustrativeResCost x

theorem illustrativeTotalCost_def (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    illustrativeTotalCost wStrat x s₁ a =
      illustrativeOpCost wStrat x s₁ a + linearReservationCost illustrativeResCost x :=
  rfl

/-- Embed a concrete 4-period illustrative trajectory `(s₁, a)` into a deterministic
`FiniteHorizonMDP` on `Fin 5` (indexed by time step along the trajectory) with unit discount `1`
and action type `Unit`, connecting `DynamicProgramming.policyValue` directly to
`-illustrativeOpCost`. -/
noncomputable def illustrativeActionMDP (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) : FiniteHorizonMDP (Fin 5) Unit 4 where
  feasibleActions _ _ := {()}
  feasibleActions_nonempty _ _ := Finset.singleton_nonempty ()
  transition t _ _ r' := if r' = t.succ then 1 else 0
  transition_nonneg _ _ _ _ := by split_ifs <;> norm_num
  transition_sum_eq_one t _ _ := by simp
  immediateCost t r _ :=
    immediateCost (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
      (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost)
      illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t)
      (illustrativeTrajectoryStates s₁ a r) (illustrativeFlows t).inflow
      (fun _ ↦ illustrativeExitUpper) (a t)
  terminalValue r :=
    -standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
      (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost)
      (illustrativeTrajectoryStates s₁ a r)
  discount := 1
  discount_nonneg := by norm_num

/-- Deterministic policy following the fixed trajectory in `illustrativeActionMDP`. -/
noncomputable def illustrativeActionPolicy (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    DeterministicPolicy (illustrativeActionMDP wStrat x s₁ a) where
  act _ _ := ()
  act_mem _ _ := Finset.mem_singleton_self ()

/-- Bridge to `DynamicProgramming.policyValue`: evaluating `illustrativeActionPolicy` in
`illustrativeActionMDP` from stage `0` equals `-illustrativeOpCost wStrat x s₁ a`. -/
theorem illustrativeActionMDP_policyValue_eq_neg_opCost (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    policyValue (illustrativeActionMDP wStrat x s₁ a)
      (illustrativeActionPolicy wStrat x s₁ a).toStochastic 0 =
      -illustrativeOpCost wStrat x s₁ a := by
  let M := illustrativeActionMDP wStrat x s₁ a
  let π := illustrativeActionPolicy wStrat x s₁ a
  let nextF : Fin 4 → Fin 5 → Unit → Fin 5 := fun t _ _ ↦ t.succ
  have hdet : ∀ t s u, M.transition t s u (nextF t s u) = 1 := fun t s u ↦ by
    simp [M, illustrativeActionMDP, nextF]
  have htraj : ∀ r : Fin 5, detTrajectoryStates nextF π 0 r = r := fun r ↦
    Fin.induction (detTrajectoryStates_zero nextF π 0)
      (fun t _ ↦ detTrajectoryStates_succ _ _ _ t) r
  rw [← detTrajectoryValue_eq_policyValue M nextF hdet π 0, detTrajectoryValue_def,
    illustrativeOpCost_def]
  simp_rw [htraj]
  simp only [M, illustrativeActionMDP, one_pow, one_mul, Finset.sum_neg_distrib]
  ring

/-! ### 3. Reusable helper lemmas for trajectory coordinates and holding/execution bounds -/

private lemma exit_holding_linear_lb {m : ℝ} (hm_lo : -24 ≤ m) (hm_hi : m ≤ 12) (s : ℝ) :
    m * s ≤ piecewiseExitHolding 12 24 s := by
  rcases le_total s 0 with hs | hs
  · have hneg := piecewiseExitHolding_ge_neg (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (0 : ℝ) ≤ 24) s
    have hmul : m * s ≤ -24 * s := mul_le_mul_of_nonpos_right hm_lo hs
    linarith
  · have hpos := piecewiseExitHolding_ge_pos (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (0 : ℝ) ≤ 24) s
    have hmul : m * s ≤ 12 * s := mul_le_mul_of_nonneg_right hm_hi hs
    linarith

private lemma single_holding_linear_lb {m : ℝ} (hm_lo : -24 ≤ m) (hm_hi : m ≤ 12)
    (s : State (Fin 1) (Fin 1)) :
    m * (s.entry 0 + s.exit 0) + (15 - m) * s.entry 0 ≤
      totalHoldingCost (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
        (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost) s := by
  rw [totalHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique]
  simp only [Fin.default_eq_zero, linearEntryHolding_def, illustrativeEntryHoldingCost,
    illustrativeExitHoldingCost, illustrativeBackorderCost]
  linarith [exit_holding_linear_lb hm_lo hm_hi (s.exit 0)]

private lemma single_standard_holding_linear_lb {m : ℝ} (hm_lo : -24 ≤ m) (hm_hi : m ≤ 12)
    (s : State (Fin 1) (Fin 1)) :
    m * (s.entry 0 + s.exit 0) + (15 - m) * s.entry 0 ≤
      standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
        (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost) s := by
  rw [standardHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique]
  simp only [Fin.default_eq_zero, linearEntryHolding_def, illustrativeEntryHoldingCost,
    illustrativeExitHoldingCost, illustrativeBackorderCost]
  linarith [exit_holding_linear_lb hm_lo hm_hi (s.exit 0)]

private lemma eval_single_holding (e y : ℝ) :
    totalHoldingCost (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
      (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost)
      (⟨fun _ ↦ e, fun _ ↦ y⟩ : State (Fin 1) (Fin 1)) =
      15 * e + 12 * posPart y + 24 * negPart y := by
  rw [totalHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique]
  simp only [linearEntryHolding_def, piecewiseExitHolding_def,
    illustrativeEntryHoldingCost, illustrativeExitHoldingCost, illustrativeBackorderCost]
  ring

private lemma eval_single_standard_holding (e y : ℝ) :
    standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
      (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost)
      (⟨fun _ ↦ e, fun _ ↦ y⟩ : State (Fin 1) (Fin 1)) =
      15 * e + 12 * posPart y + 24 * negPart y := by
  rw [standardHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique]
  simp only [linearEntryHolding_def, piecewiseExitHolding_def,
    illustrativeEntryHoldingCost, illustrativeExitHoldingCost, illustrativeBackorderCost]
  ring

private lemma trajectory_coords (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    (illustrativeTrajectoryStates s₁ a 0).entry 0 = s₁.entry 0 ∧
      (illustrativeTrajectoryStates s₁ a 0).exit 0 = s₁.exit 0 ∧
      (illustrativeTrajectoryStates s₁ a 1).entry 0 = s₁.entry 0 - a 0 + 8 ∧
      (illustrativeTrajectoryStates s₁ a 1).exit 0 = s₁.exit 0 + a 0 - 8 ∧
      (illustrativeTrajectoryStates s₁ a 2).entry 0 =
        (illustrativeTrajectoryStates s₁ a 1).entry 0 - a 1 + 8 ∧
      (illustrativeTrajectoryStates s₁ a 2).exit 0 =
        (illustrativeTrajectoryStates s₁ a 1).exit 0 + a 1 - 8 ∧
      (illustrativeTrajectoryStates s₁ a 3).entry 0 =
        (illustrativeTrajectoryStates s₁ a 2).entry 0 - a 2 ∧
      (illustrativeTrajectoryStates s₁ a 3).exit 0 =
        (illustrativeTrajectoryStates s₁ a 2).exit 0 + a 2 - 8 ∧
      (illustrativeTrajectoryStates s₁ a 4).entry 0 =
        (illustrativeTrajectoryStates s₁ a 3).entry 0 - a 3 ∧
      (illustrativeTrajectoryStates s₁ a 4).exit 0 =
        (illustrativeTrajectoryStates s₁ a 3).exit 0 + a 3 := by
  have h0 : illustrativeTrajectoryStates s₁ a 0 = s₁ := illustrativeTrajectoryStates_zero s₁ a
  have h1 : illustrativeTrajectoryStates s₁ a 1 =
      nextState (illustrativeTrajectoryStates s₁ a 0) (fun _ ↦ a 0) (illustrativeFlows 0) :=
    illustrativeTrajectoryStates_succ s₁ a 0
  have h2 : illustrativeTrajectoryStates s₁ a 2 =
      nextState (illustrativeTrajectoryStates s₁ a 1) (fun _ ↦ a 1) (illustrativeFlows 1) :=
    illustrativeTrajectoryStates_succ s₁ a 1
  have h3 : illustrativeTrajectoryStates s₁ a 3 =
      nextState (illustrativeTrajectoryStates s₁ a 2) (fun _ ↦ a 2) (illustrativeFlows 2) :=
    illustrativeTrajectoryStates_succ s₁ a 2
  have h4 : illustrativeTrajectoryStates s₁ a 4 =
      nextState (illustrativeTrajectoryStates s₁ a 3) (fun _ ↦ a 3) (illustrativeFlows 3) :=
    illustrativeTrajectoryStates_succ s₁ a 3
  refine ⟨by rw [h0], by rw [h0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h0, nextState_entry, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeInflow]
  · rw [h1, h0, nextState_exit, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeOutflow]
  · rw [h2, nextState_entry, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeInflow]
  · rw [h2, nextState_exit, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeOutflow]
  · rw [h3, nextState_entry, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeInflow]
  · rw [h3, nextState_exit, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeOutflow]
  · rw [h4, nextState_entry, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeInflow]
  · rw [h4, nextState_exit, Fintype.sum_unique]; simp [illustrativeFlows, illustrativeOutflow]

private lemma illustrativeOpCost_expand (wStrat : ℝ) (x : Fin 2 → Fin 4 → ℝ)
    (s₁ : State (Fin 1) (Fin 1)) (a : Fin 4 → ℝ) :
    let hE := fun _ : Fin 1 ↦ linearEntryHolding illustrativeEntryHoldingCost
    let hX := fun _ : Fin 1 ↦
      piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost
    let traj := illustrativeTrajectoryStates s₁ a
    illustrativeOpCost wStrat x s₁ a =
      (totalHoldingCost hE hX (traj 0) + minExecutionCost illustrativeLanes
        (illustrativeExecCost wStrat 0) (fun k ↦ x k 0) (traj 0) (illustrativeFlows 0).inflow
        (fun _ ↦ illustrativeExitUpper) (a 0)) +
      (totalHoldingCost hE hX (traj 1) + minExecutionCost illustrativeLanes
        (illustrativeExecCost wStrat 1) (fun k ↦ x k 1) (traj 1) (illustrativeFlows 1).inflow
        (fun _ ↦ illustrativeExitUpper) (a 1)) +
      (totalHoldingCost hE hX (traj 2) + minExecutionCost illustrativeLanes
        (illustrativeExecCost wStrat 2) (fun k ↦ x k 2) (traj 2) (illustrativeFlows 2).inflow
        (fun _ ↦ illustrativeExitUpper) (a 2)) +
      (totalHoldingCost hE hX (traj 3) + minExecutionCost illustrativeLanes
        (illustrativeExecCost wStrat 3) (fun k ↦ x k 3) (traj 3) (illustrativeFlows 3).inflow
        (fun _ ↦ illustrativeExitUpper) (a 3)) +
      standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
        (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost) (traj 4) := by
  rw [illustrativeOpCost_def, Fin.sum_univ_four]
  simp only [immediateCost_def, Fin.isValue]; rfl

private lemma illustrativeOpCost_dual_lb {wStrat m2 m3 : ℝ} {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ} {c0 c1 c2 c3 : ℝ}
    (hm2_lo : -24 ≤ m2) (hm2_hi : m2 ≤ 12) (hm3_lo : -24 ≤ m3) (hm3_hi : m3 ≤ 12)
    (he0 : c0 ≤ minExecutionCost illustrativeLanes (illustrativeExecCost wStrat 0) (fun k ↦ x k 0)
      (illustrativeTrajectoryStates s₁ a 0) (illustrativeFlows 0).inflow
      (fun _ ↦ illustrativeExitUpper) (a 0))
    (he1 : c1 ≤ minExecutionCost illustrativeLanes (illustrativeExecCost wStrat 1) (fun k ↦ x k 1)
      (illustrativeTrajectoryStates s₁ a 1) (illustrativeFlows 1).inflow
      (fun _ ↦ illustrativeExitUpper) (a 1))
    (he2 : c2 ≤ minExecutionCost illustrativeLanes (illustrativeExecCost wStrat 2) (fun k ↦ x k 2)
      (illustrativeTrajectoryStates s₁ a 2) (illustrativeFlows 2).inflow
      (fun _ ↦ illustrativeExitUpper) (a 2))
    (he3 : c3 ≤ minExecutionCost illustrativeLanes (illustrativeExecCost wStrat 3) (fun k ↦ x k 3)
      (illustrativeTrajectoryStates s₁ a 3) (illustrativeFlows 3).inflow
      (fun _ ↦ illustrativeExitUpper) (a 3)) :
    (12 * (s₁.entry 0 + s₁.exit 0) + 3 * (illustrativeTrajectoryStates s₁ a 0).entry 0) +
      (12 * (s₁.entry 0 + s₁.exit 0) + 3 * (illustrativeTrajectoryStates s₁ a 1).entry 0) +
      (m2 * (s₁.entry 0 + s₁.exit 0) + (15 - m2) * (illustrativeTrajectoryStates s₁ a 2).entry 0) +
      (m3 * (s₁.entry 0 + s₁.exit 0 - 8) +
        (15 - m3) * (illustrativeTrajectoryStates s₁ a 3).entry 0) +
      (-24 * (s₁.entry 0 + s₁.exit 0 - 8) + 39 * (illustrativeTrajectoryStates s₁ a 4).entry 0) +
      (c0 + c1 + c2 + c3) ≤
    illustrativeOpCost wStrat x s₁ a := by
  rw [illustrativeOpCost_expand]
  obtain ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ := trajectory_coords s₁ a
  have hh0 := single_holding_linear_lb (by norm_num) (by norm_num : (12 : ℝ) ≤ 12)
    (illustrativeTrajectoryStates s₁ a 0)
  have hh1 := single_holding_linear_lb (by norm_num) (by norm_num : (12 : ℝ) ≤ 12)
    (illustrativeTrajectoryStates s₁ a 1)
  have hh2 := single_holding_linear_lb hm2_lo hm2_hi (illustrativeTrajectoryStates s₁ a 2)
  have hh3 := single_holding_linear_lb hm3_lo hm3_hi (illustrativeTrajectoryStates s₁ a 3)
  have hh4 := single_standard_holding_linear_lb (by norm_num) (by norm_num : (-24 : ℝ) ≤ 12)
    (illustrativeTrajectoryStates s₁ a 4)
  have hs2 : (illustrativeTrajectoryStates s₁ a 2).entry 0 +
      (illustrativeTrajectoryStates s₁ a 2).exit 0 = s₁.entry 0 + s₁.exit 0 := by linarith
  have hs3 : (illustrativeTrajectoryStates s₁ a 3).entry 0 +
      (illustrativeTrajectoryStates s₁ a 3).exit 0 = s₁.entry 0 + s₁.exit 0 - 8 := by linarith
  rw [hs2] at hh2; rw [hs3] at hh3
  linarith

private lemma state_eq_of_coords {s : State (Fin 1) (Fin 1)} {e y : ℝ}
    (he : s.entry 0 = e) (hy : s.exit 0 = y) : s = ⟨fun _ ↦ e, fun _ ↦ y⟩ := by
  ext i <;> rw [Subsingleton.elim i 0] <;> [exact he; exact hy]

private lemma illustrativeInitCap_nonneg (k : Fin 2) (t : Fin 4) : 0 ≤ illustrativeInitCap k t := by
  fin_cases k <;> fin_cases t <;> norm_num [illustrativeInitCap]

private lemma illustrativeOptCap_nonneg (k : Fin 2) (t : Fin 4) : 0 ≤ illustrativeOptCap k t := by
  fin_cases k <;> fin_cases t <;> norm_num [illustrativeOptCap]

private lemma illustrativeOptCapAlt_nonneg (k : Fin 2) (t : Fin 4) :
    0 ≤ illustrativeOptCapAlt k t := by
  fin_cases k <;> fin_cases t <;> norm_num [illustrativeOptCapAlt]

private lemma illustrative_minExec_eq_le {wStrat : ℝ} (t : Fin 4) {x : Fin 2 → Fin 4 → ℝ}
    {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hx0 : 0 ≤ x 0 t) (hx1 : 0 ≤ x 1 t) (ha0 : 0 ≤ a) (hacap : a ≤ x 0 t + x 1 t)
    (haentry : a ≤ s.entry 0 + (illustrativeFlows t).inflow 0)
    (haexit : a ≤ illustrativeExitUpper - s.exit 0)
    (hw : wStrat ≤ illustrativeSpotCost t) :
    minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a =
      wStrat * min a (x 0 t) + illustrativeSpotCost t * (a - min a (x 0 t)) := by
  simpa [illustrativeExecCost] using
    minExecutionCost_singleLane_twoCarriers_le (lanes := illustrativeLanes)
      (w := illustrativeExecCost wStrat t) (x := fun k ↦ x k t) (s := s)
      (q := (illustrativeFlows t).inflow) (exitCap := fun _ ↦ illustrativeExitUpper) (A := a)
      illustrativeLanes_def hx0 hx1 ha0 hacap haentry haexit
      (by simpa [illustrativeExecCost] using hw)

private lemma illustrative_minExec_eq_ge {wStrat : ℝ} (t : Fin 4) {x : Fin 2 → Fin 4 → ℝ}
    {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hx0 : 0 ≤ x 0 t) (hx1 : 0 ≤ x 1 t) (ha0 : 0 ≤ a) (hacap : a ≤ x 0 t + x 1 t)
    (haentry : a ≤ s.entry 0 + (illustrativeFlows t).inflow 0)
    (haexit : a ≤ illustrativeExitUpper - s.exit 0)
    (hw : illustrativeSpotCost t ≤ wStrat) :
    minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a =
      illustrativeSpotCost t * min a (x 1 t) + wStrat * (a - min a (x 1 t)) := by
  simpa [illustrativeExecCost] using
    minExecutionCost_singleLane_twoCarriers_ge (lanes := illustrativeLanes)
      (w := illustrativeExecCost wStrat t) (x := fun k ↦ x k t) (s := s)
      (q := (illustrativeFlows t).inflow) (exitCap := fun _ ↦ illustrativeExitUpper) (A := a)
      illustrativeLanes_def hx0 hx1 ha0 hacap haentry haexit
      (by simpa [illustrativeExecCost] using hw)

private lemma minExec_lb_of_le {wStrat wVal sVal cVal : ℝ} (t : Fin 4) {x : Fin 2 → Fin 4 → ℝ}
    {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hx0 : 0 ≤ x 0 t) (hx1 : 0 ≤ x 1 t) (ha0 : 0 ≤ a) (hacap : a ≤ x 0 t + x 1 t)
    (haentry : a ≤ s.entry 0 + (illustrativeFlows t).inflow 0)
    (haexit : a ≤ illustrativeExitUpper - s.exit 0)
    (hwEq : wStrat = wVal) (hsEq : illustrativeSpotCost t = sVal) (hcEq : x 0 t = cVal)
    (hw : wVal ≤ sVal) :
    sVal * (a - cVal) + wVal * cVal ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a ∧
    wVal * a ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a := by
  rw [illustrative_minExec_eq_le t hx0 hx1 ha0 hacap haentry haexit (by linarith), hwEq, hsEq, hcEq]
  have h1 : 0 ≤ (sVal - wVal) * (cVal - min a cVal) :=
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (min_le_right a cVal))
  have h2 : 0 ≤ (sVal - wVal) * (a - min a cVal) :=
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (min_le_left a cVal))
  constructor <;> linarith

private lemma minExec_lb_of_ge {wStrat wVal sVal cVal : ℝ} (t : Fin 4) {x : Fin 2 → Fin 4 → ℝ}
    {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hx0 : 0 ≤ x 0 t) (hx1 : 0 ≤ x 1 t) (ha0 : 0 ≤ a) (hacap : a ≤ x 0 t + x 1 t)
    (haentry : a ≤ s.entry 0 + (illustrativeFlows t).inflow 0)
    (haexit : a ≤ illustrativeExitUpper - s.exit 0)
    (hwEq : wStrat = wVal) (hsEq : illustrativeSpotCost t = sVal) (hcEq : x 1 t = cVal)
    (hw : sVal ≤ wVal) :
    wVal * (a - cVal) + sVal * cVal ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a ∧
    sVal * a ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a := by
  rw [illustrative_minExec_eq_ge t hx0 hx1 ha0 hacap haentry haexit (by linarith), hwEq, hsEq, hcEq]
  have h1 : 0 ≤ (wVal - sVal) * (cVal - min a cVal) :=
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (min_le_right a cVal))
  have h2 : 0 ≤ (wVal - sVal) * (a - min a cVal) :=
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (min_le_left a cVal))
  constructor <;> linarith

private lemma minExec_mid_slope_of_ge {wStrat m wVal sVal cVal : ℝ} (t : Fin 4)
    {x : Fin 2 → Fin 4 → ℝ} {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hx0 : 0 ≤ x 0 t) (hx1 : 0 ≤ x 1 t) (ha0 : 0 ≤ a) (hacap : a ≤ x 0 t + x 1 t)
    (haentry : a ≤ s.entry 0 + (illustrativeFlows t).inflow 0)
    (haexit : a ≤ illustrativeExitUpper - s.exit 0)
    (hwEq : wStrat = wVal) (hsEq : illustrativeSpotCost t = sVal) (hcEq : x 1 t = cVal)
    (hm_lo : sVal ≤ m) (hm_hi : m ≤ wVal) :
    m * (a - cVal) + sVal * cVal ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t) s
        (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a := by
  rw [illustrative_minExec_eq_ge t hx0 hx1 ha0 hacap haentry haexit (by linarith), hwEq, hsEq, hcEq]
  rcases le_total a cVal with hle | hge
  · rw [min_eq_left hle]
    have hmul : 0 ≤ (m - sVal) * (cVal - a) :=
      mul_nonneg (sub_nonneg.mpr hm_lo) (sub_nonneg.mpr hle)
    linarith
  · rw [min_eq_right hge]
    have hmul : 0 ≤ (wVal - m) * (a - cVal) :=
      mul_nonneg (sub_nonneg.mpr hm_hi) (sub_nonneg.mpr hge)
    linarith

private lemma eval_minExec_le {wStrat : ℝ} {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ} (t : Fin 4) {sVal : State (Fin 1) (Fin 1)}
    (hs : illustrativeTrajectoryStates s₁ a t.castSucc = sVal)
    (hx : ∀ k t, 0 ≤ x k t) (hfeas : IsFeasibleIllustrativePlan x s₁ a)
    (hw : wStrat ≤ illustrativeSpotCost t) :
    minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t)
        sVal (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) (a t) =
      wStrat * min (a t) (x 0 t) + illustrativeSpotCost t * (a t - min (a t) (x 0 t)) :=
  illustrative_minExec_eq_le t (hx 0 t) (hx 1 t) (hfeas.1 t).1 (hfeas.1 t).2.2.1
    (by simpa [hs] using (hfeas.1 t).2.2.2.1) (by simpa [hs] using (hfeas.1 t).2.2.2.2) hw

private lemma eval_minExec_ge {wStrat : ℝ} {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ} (t : Fin 4) {sVal : State (Fin 1) (Fin 1)}
    (hs : illustrativeTrajectoryStates s₁ a t.castSucc = sVal)
    (hx : ∀ k t, 0 ≤ x k t) (hfeas : IsFeasibleIllustrativePlan x s₁ a)
    (hw : illustrativeSpotCost t ≤ wStrat) :
    minExecutionCost illustrativeLanes (illustrativeExecCost wStrat t) (fun k ↦ x k t)
        sVal (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) (a t) =
      illustrativeSpotCost t * min (a t) (x 1 t) + wStrat * (a t - min (a t) (x 1 t)) :=
  illustrative_minExec_eq_ge t (hx 0 t) (hx 1 t) (hfeas.1 t).1 (hfeas.1 t).2.2.1
    (by simpa [hs] using (hfeas.1 t).2.2.2.1) (by simpa [hs] using (hfeas.1 t).2.2.2.2) hw

private lemma plan_feasible_of_states {x : Fin 2 → Fin 4 → ℝ} {s₁ : State (Fin 1) (Fin 1)}
    {a : Fin 4 → ℝ} {e0 y0 e1 y1 e2 y2 e3 y3 e4 y4 : ℝ}
    (h0 : illustrativeTrajectoryStates s₁ a 0 = ⟨fun _ ↦ e0, fun _ ↦ y0⟩)
    (h1 : illustrativeTrajectoryStates s₁ a 1 = ⟨fun _ ↦ e1, fun _ ↦ y1⟩)
    (h2 : illustrativeTrajectoryStates s₁ a 2 = ⟨fun _ ↦ e2, fun _ ↦ y2⟩)
    (h3 : illustrativeTrajectoryStates s₁ a 3 = ⟨fun _ ↦ e3, fun _ ↦ y3⟩)
    (h4 : illustrativeTrajectoryStates s₁ a 4 = ⟨fun _ ↦ e4, fun _ ↦ y4⟩)
    (ha0 : 0 ≤ a 0 ∧ a 0 ≤ 10 ∧ a 0 ≤ x 0 0 + x 1 0 ∧ a 0 ≤ e0 + 8 ∧ a 0 ≤ 10 - y0)
    (ha1 : 0 ≤ a 1 ∧ a 1 ≤ 10 ∧ a 1 ≤ x 0 1 + x 1 1 ∧ a 1 ≤ e1 + 8 ∧ a 1 ≤ 10 - y1)
    (ha2 : 0 ≤ a 2 ∧ a 2 ≤ 10 ∧ a 2 ≤ x 0 2 + x 1 2 ∧ a 2 ≤ e2 ∧ a 2 ≤ 10 - y2)
    (ha3 : 0 ≤ a 3 ∧ a 3 ≤ 10 ∧ a 3 ≤ x 0 3 + x 1 3 ∧ a 3 ≤ e3 ∧ a 3 ≤ 10 - y3)
    (hs0 : 0 ≤ e0 ∧ e0 ≤ 10 ∧ -10 ≤ y0 ∧ y0 ≤ 10)
    (hs1 : 0 ≤ e1 ∧ e1 ≤ 10 ∧ -10 ≤ y1 ∧ y1 ≤ 10)
    (hs2 : 0 ≤ e2 ∧ e2 ≤ 10 ∧ -10 ≤ y2 ∧ y2 ≤ 10)
    (hs3 : 0 ≤ e3 ∧ e3 ≤ 10 ∧ -10 ≤ y3 ∧ y3 ≤ 10)
    (hs4 : 0 ≤ e4 ∧ e4 ≤ 10 ∧ -10 ≤ y4 ∧ y4 ≤ 10) :
    IsFeasibleIllustrativePlan x s₁ a := by
  rw [isFeasibleIllustrativePlan_def]
  constructor
  · intro t
    fin_cases t
    · simpa [h0, illustrativeMaxVol, illustrativeFlows, illustrativeInflow, illustrativeExitUpper]
        using ha0
    · simpa [h1, illustrativeMaxVol, illustrativeFlows, illustrativeInflow, illustrativeExitUpper]
        using ha1
    · simpa [h2, illustrativeMaxVol, illustrativeFlows, illustrativeInflow, illustrativeExitUpper]
        using ha2
    · simpa [h3, illustrativeMaxVol, illustrativeFlows, illustrativeInflow, illustrativeExitUpper]
        using ha3
  · intro r
    fin_cases r
    · simpa [h0, illustrativeEntryCap, illustrativeExitLower, illustrativeExitUpper] using hs0
    · simpa [h1, illustrativeEntryCap, illustrativeExitLower, illustrativeExitUpper] using hs1
    · simpa [h2, illustrativeEntryCap, illustrativeExitLower, illustrativeExitUpper] using hs2
    · simpa [h3, illustrativeEntryCap, illustrativeExitLower, illustrativeExitUpper] using hs3
    · simpa [h4, illustrativeEntryCap, illustrativeExitLower, illustrativeExitUpper] using hs4

/-! ### 4. Table 1 (`x^0`) global optimality in Section 5.2.2 (`wStrat = 2.94`) -/

/-- Optimal initial state `s₁ = (0, 6)` for the Table 1 capacity arrangement `x^0`. -/
def illustrativeInitStateSix : State (Fin 1) (Fin 1) :=
  ⟨fun _ ↦ 0, fun _ ↦ 6⟩

/-- Optimal 4-period action vector `a = (4, 6, 6, 0)` for the Table 1 capacity arrangement `x^0`. -/
def illustrativeInitOptAction : Fin 4 → ℝ := ![4, 6, 6, 0]

/-- Exact linear capacity reservation cost of `illustrativeInitCap` (`x^0`):
`4 * 8.52 + 3 * 4.46 + 2 * 4.25 + 4 * 9.70 = 94.76 = 2369 / 25`. -/
theorem linearReservationCost_illustrativeInitCap :
    linearReservationCost illustrativeResCost illustrativeInitCap = 2369 / 25 := by
  rw [linearReservationCost_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, Fin.isValue, illustrativeResCost, illustrativeInitCap]; norm_num

private lemma init_witness_traj_states :
    illustrativeTrajectoryStates illustrativeInitStateSix illustrativeInitOptAction 0 =
        ⟨fun _ ↦ 0, fun _ ↦ 6⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateSix illustrativeInitOptAction 1 =
        ⟨fun _ ↦ 4, fun _ ↦ 2⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateSix illustrativeInitOptAction 2 =
        ⟨fun _ ↦ 6, fun _ ↦ 0⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateSix illustrativeInitOptAction 3 =
        ⟨fun _ ↦ 0, fun _ ↦ -2⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateSix illustrativeInitOptAction 4 =
        ⟨fun _ ↦ 0, fun _ ↦ -2⟩ := by
  have ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ :=
    trajectory_coords illustrativeInitStateSix illustrativeInitOptAction
  have hse : illustrativeInitStateSix.entry 0 = 0 := rfl
  have hsy : illustrativeInitStateSix.exit 0 = 6 := rfl
  have ⟨ha0, ha1, ha2, ha3⟩ : illustrativeInitOptAction 0 = 4 ∧
      illustrativeInitOptAction 1 = 6 ∧ illustrativeInitOptAction 2 = 6 ∧
      illustrativeInitOptAction 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith)⟩

/-- Feasibility of `(s₁ = (0, 6), a = (4, 6, 6, 0))` under Table 1 capacities `x^0`. -/
theorem illustrative_x0_cap_witness_feasible :
    IsFeasibleIllustrativePlan illustrativeInitCap illustrativeInitStateSix
      illustrativeInitOptAction := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := init_witness_traj_states
  exact plan_feasible_of_states h0 h1 h2 h3 h4
    (by norm_num [illustrativeInitOptAction, illustrativeInitCap])
    (by norm_num [illustrativeInitOptAction, illustrativeInitCap])
    (by norm_num [illustrativeInitOptAction, illustrativeInitCap])
    (by norm_num [illustrativeInitOptAction, illustrativeInitCap])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact operational cost `462.46 = 23123 / 50` of the witness plan under `x^0` with
`wStrat = 2.94`. -/
theorem illustrative_x0_cap_witness_opCost :
    illustrativeOpCost illustrativeStratExecCostCap illustrativeInitCap illustrativeInitStateSix
      illustrativeInitOptAction = 23123 / 50 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := init_witness_traj_states
  have hfeas := illustrative_x0_cap_witness_feasible
  have hw : ∀ t : Fin 4, illustrativeStratExecCostCap ≤ illustrativeSpotCost t := fun t ↦ by
    fin_cases t <;> norm_num [illustrativeStratExecCostCap, illustrativeSpotCost]
  rw [illustrativeOpCost_expand, h0, h1, h2, h3, h4,
    eval_minExec_le 0 h0 illustrativeInitCap_nonneg hfeas (hw 0),
    eval_minExec_le 1 h1 illustrativeInitCap_nonneg hfeas (hw 1),
    eval_minExec_le 2 h2 illustrativeInitCap_nonneg hfeas (hw 2),
    eval_minExec_le 3 h3 illustrativeInitCap_nonneg hfeas (hw 3),
    eval_single_holding, eval_single_holding, eval_single_holding, eval_single_holding,
    eval_single_standard_holding]
  norm_num [illustrativeStratExecCostCap, illustrativeSpotCost, illustrativeInitCap,
    illustrativeInitOptAction, posPart_def, negPart_def]

/-- Exact total cost `557.22 = 27861 / 50` (reported as `557.2` in Section 5.2.2) of the witness
plan under `x^0` with `wStrat = 2.94`. -/
theorem illustrative_x0_cap_witness_totalCost :
    illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap illustrativeInitStateSix
      illustrativeInitOptAction = 27861 / 50 := by
  rw [illustrativeTotalCost_def, illustrative_x0_cap_witness_opCost,
    linearReservationCost_illustrativeInitCap]; norm_num

/-- Global continuous lower bound for Table 1 (`x^0`) in Section 5.2.2 (`wStrat = 2.94`):
every feasible real initial state `s₁` and real action vector `a` incurs operational cost at least
`462.46 = 23123 / 50`. -/
theorem illustrative_x0_cap_opCost_ge {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ}
    (hfeas : IsFeasibleIllustrativePlan illustrativeInitCap s₁ a) :
    23123 / 50 ≤ illustrativeOpCost illustrativeStratExecCostCap illustrativeInitCap s₁ a := by
  obtain ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ := trajectory_coords s₁ a
  have hdual := illustrativeOpCost_dual_lb (wStrat := illustrativeStratExecCostCap)
    (x := illustrativeInitCap) (s₁ := s₁) (a := a) (m2 := 6) (m3 := -24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostCap) (wVal := 294 / 100)
      (sVal := 7) (cVal := 4) 0 (illustrativeInitCap_nonneg 0 0) (illustrativeInitCap_nonneg 1 0)
      (hfeas.1 0).1 (hfeas.1 0).2.2.1 (hfeas.1 0).2.2.2.1 (hfeas.1 0).2.2.2.2
      rfl rfl rfl (by norm_num)).1
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostCap) (wVal := 294 / 100)
      (sVal := 22) (cVal := 3) 1 (illustrativeInitCap_nonneg 0 1) (illustrativeInitCap_nonneg 1 1)
      (hfeas.1 1).1 (hfeas.1 1).2.2.1 (hfeas.1 1).2.2.2.1 (hfeas.1 1).2.2.2.2
      rfl rfl rfl (by norm_num)).1
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostCap) (wVal := 294 / 100)
      (sVal := 7) (cVal := 2) 2 (illustrativeInitCap_nonneg 0 2) (illustrativeInitCap_nonneg 1 2)
      (hfeas.1 2).1 (hfeas.1 2).2.2.1 (hfeas.1 2).2.2.2.1 (hfeas.1 2).2.2.2.2
      rfl rfl rfl (by norm_num)).1
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostCap) (wVal := 294 / 100)
      (sVal := 22) (cVal := 4) 3 (illustrativeInitCap_nonneg 0 3) (illustrativeInitCap_nonneg 1 3)
      (hfeas.1 3).1 (hfeas.1 3).2.2.1 (hfeas.1 3).2.2.2.1 (hfeas.1 3).2.2.2.2
      rfl rfl rfl (by norm_num)).2
  have he0_nn := (hfeas.2 0).1; have he3_nn := (hfeas.2 3).1; have he4_nn := (hfeas.2 4).1
  have ha0_exit : a 0 ≤ 10 - (illustrativeTrajectoryStates s₁ a 0).exit 0 := (hfeas.1 0).2.2.2.2
  have ha2_cap := (hfeas.1 2).2.2.1
  have hc0 : illustrativeInitCap 0 2 = 2 := rfl; have hc1 : illustrativeInitCap 1 2 = 4 := rfl
  linarith

/-- Global continuous total-cost lower bound for Table 1 (`x^0`) in Section 5.2.2 (`wStrat = 2.94`):
every feasible real initial state `s₁` and real action vector `a` incurs total cost at least
`557.22 = 27861 / 50`. -/
theorem illustrative_x0_cap_totalCost_ge {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ}
    (hfeas : IsFeasibleIllustrativePlan illustrativeInitCap s₁ a) :
    27861 / 50 ≤ illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap s₁ a := by
  rw [illustrativeTotalCost_def, linearReservationCost_illustrativeInitCap]
  linarith [illustrative_x0_cap_opCost_ge hfeas]

/-! ### 5. Table 1 (`x^0`) optimality in Section 5.2.1 (`wStrat = 14.7`) and erratum -/

/-- Exact operational cost `537.5 = 1075 / 2` of the witness plan `(s₁ = (0, 6), a = (4, 6, 6, 0))`
under `x^0` with Section 5.2.1 strategic execution rate `wStrat = 14.7`. -/
theorem illustrative_x0_op_witness_opCost :
    illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap illustrativeInitStateSix
      illustrativeInitOptAction = 1075 / 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := init_witness_traj_states
  have hfeas := illustrative_x0_cap_witness_feasible
  rw [illustrativeOpCost_expand, h0, h1, h2, h3, h4,
    eval_minExec_ge 0 h0 illustrativeInitCap_nonneg hfeas
      (by norm_num [illustrativeStratExecCostOp, illustrativeSpotCost]),
    eval_minExec_le 1 h1 illustrativeInitCap_nonneg hfeas
      (by norm_num [illustrativeStratExecCostOp, illustrativeSpotCost]),
    eval_minExec_ge 2 h2 illustrativeInitCap_nonneg hfeas
      (by norm_num [illustrativeStratExecCostOp, illustrativeSpotCost]),
    eval_minExec_le 3 h3 illustrativeInitCap_nonneg hfeas
      (by norm_num [illustrativeStratExecCostOp, illustrativeSpotCost]),
    eval_single_holding, eval_single_holding, eval_single_holding, eval_single_holding,
    eval_single_standard_holding]
  norm_num [illustrativeStratExecCostOp, illustrativeSpotCost, illustrativeInitCap,
    illustrativeInitOptAction, posPart_def, negPart_def]

/-- Global continuous lower bound for Table 1 (`x^0`) in Section 5.2.1 (`wStrat = 14.7`):
every feasible real initial state `s₁` and real action vector `a` incurs operational cost at least
`537.5 = 1075 / 2`. -/
theorem illustrative_x0_op_opCost_ge {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ}
    (hfeas : IsFeasibleIllustrativePlan illustrativeInitCap s₁ a) :
    1075 / 2 ≤ illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap s₁ a := by
  obtain ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ := trajectory_coords s₁ a
  have hdual := illustrativeOpCost_dual_lb (wStrat := illustrativeStratExecCostOp)
    (x := illustrativeInitCap) (s₁ := s₁) (a := a) (m2 := 77 / 10) (m3 := -24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (minExec_mid_slope_of_ge (wStrat := illustrativeStratExecCostOp) (m := 87 / 10)
      (wVal := 147 / 10) (sVal := 7) (cVal := 4) 0 (illustrativeInitCap_nonneg 0 0)
      (illustrativeInitCap_nonneg 1 0) (hfeas.1 0).1 (hfeas.1 0).2.2.1 (hfeas.1 0).2.2.2.1
      (hfeas.1 0).2.2.2.2 rfl rfl rfl (by norm_num) (by norm_num))
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
      (sVal := 22) (cVal := 3) 1 (illustrativeInitCap_nonneg 0 1) (illustrativeInitCap_nonneg 1 1)
      (hfeas.1 1).1 (hfeas.1 1).2.2.1 (hfeas.1 1).2.2.2.1 (hfeas.1 1).2.2.2.2
      rfl rfl rfl (by norm_num)).1
    (minExec_lb_of_ge (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
      (sVal := 7) (cVal := 4) 2 (illustrativeInitCap_nonneg 0 2) (illustrativeInitCap_nonneg 1 2)
      (hfeas.1 2).1 (hfeas.1 2).2.2.1 (hfeas.1 2).2.2.2.1 (hfeas.1 2).2.2.2.2
      rfl rfl rfl (by norm_num)).1
    (minExec_lb_of_le (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
      (sVal := 22) (cVal := 4) 3 (illustrativeInitCap_nonneg 0 3) (illustrativeInitCap_nonneg 1 3)
      (hfeas.1 3).1 (hfeas.1 3).2.2.1 (hfeas.1 3).2.2.2.1 (hfeas.1 3).2.2.2.2
      rfl rfl rfl (by norm_num)).2
  have ha0_exit : a 0 ≤ 10 - (illustrativeTrajectoryStates s₁ a 0).exit 0 := (hfeas.1 0).2.2.2.2
  have he0_nn := (hfeas.2 0).1; have he3_nn := (hfeas.2 3).1; have he4_nn := (hfeas.2 4).1
  linarith

/-- Initial state `s₁ = (0, 8)` referenced in Section 5.2.1 (line 508) and optimal for `x^*` in
Section 5.2.2. -/
def illustrativeInitStateEight : State (Fin 1) (Fin 1) :=
  ⟨fun _ ↦ 0, fun _ ↦ 8⟩

/-- Formal resolution of the Section 5.2.1 initial-state discrepancy (lines 497 vs. 508):
at `s₁ = (0, 8)` under Table 1 capacities `x^0` and strategic rate `wStrat = 14.7`, EVERY feasible
plan incurs operational cost at least `584.2 = 2921 / 5`, strictly exceeding the minimum `537.5`
achieved at `s₁ = (0, 6)`. Thus `(0, 8)` does not maximize `V_1^*(s₁, x^0)`. -/
theorem erratum_illustrative_init_state_ne_zero_eight {a : Fin 4 → ℝ}
    (hfeas : IsFeasibleIllustrativePlan illustrativeInitCap illustrativeInitStateEight a) :
    2921 / 5 ≤
        illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap
          illustrativeInitStateEight a ∧
      illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap
          illustrativeInitStateSix illustrativeInitOptAction <
        illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap
          illustrativeInitStateEight a := by
  have hlb : 2921 / 5 ≤ illustrativeOpCost illustrativeStratExecCostOp illustrativeInitCap
      illustrativeInitStateEight a := by
    obtain ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ :=
      trajectory_coords illustrativeInitStateEight a
    have hdual := illustrativeOpCost_dual_lb (wStrat := illustrativeStratExecCostOp)
      (x := illustrativeInitCap) (s₁ := illustrativeInitStateEight) (a := a)
      (m2 := 12) (m3 := -24) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (minExec_lb_of_ge (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
        (sVal := 7) (cVal := 4) 0 (illustrativeInitCap_nonneg 0 0) (illustrativeInitCap_nonneg 1 0)
        (hfeas.1 0).1 (hfeas.1 0).2.2.1 (hfeas.1 0).2.2.2.1 (hfeas.1 0).2.2.2.2
        rfl rfl rfl (by norm_num)).2
      (minExec_lb_of_le (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
        (sVal := 22) (cVal := 3) 1 (illustrativeInitCap_nonneg 0 1) (illustrativeInitCap_nonneg 1 1)
        (hfeas.1 1).1 (hfeas.1 1).2.2.1 (hfeas.1 1).2.2.2.1 (hfeas.1 1).2.2.2.2
        rfl rfl rfl (by norm_num)).1
      (minExec_lb_of_ge (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
        (sVal := 7) (cVal := 4) 2 (illustrativeInitCap_nonneg 0 2) (illustrativeInitCap_nonneg 1 2)
        (hfeas.1 2).1 (hfeas.1 2).2.2.1 (hfeas.1 2).2.2.2.1 (hfeas.1 2).2.2.2.2
        rfl rfl rfl (by norm_num)).1
      (minExec_lb_of_le (wStrat := illustrativeStratExecCostOp) (wVal := 147 / 10)
        (sVal := 22) (cVal := 4) 3 (illustrativeInitCap_nonneg 0 3) (illustrativeInitCap_nonneg 1 3)
        (hfeas.1 3).1 (hfeas.1 3).2.2.1 (hfeas.1 3).2.2.2.1 (hfeas.1 3).2.2.2.2
        rfl rfl rfl (by norm_num)).2
    have hs0e : illustrativeInitStateEight.entry 0 = 0 := rfl
    have hs0y : illustrativeInitStateEight.exit 0 = 8 := rfl
    have ha0_exit :
        a 0 ≤ 10 - (illustrativeTrajectoryStates illustrativeInitStateEight a 0).exit 0 :=
      (hfeas.1 0).2.2.2.2
    have ha1_cap := (hfeas.1 1).2.2.1; have ha2_cap := (hfeas.1 2).2.2.1
    have hc01 : illustrativeInitCap 0 1 = 3 := rfl; have hc11 : illustrativeInitCap 1 1 = 4 := rfl
    have hc02 : illustrativeInitCap 0 2 = 2 := rfl; have hc12 : illustrativeInitCap 1 2 = 4 := rfl
    have he4_nn := (hfeas.2 4).1
    linarith
  refine ⟨hlb, ?_⟩
  rw [illustrative_x0_op_witness_opCost]; linarith

/-! ### 6. Table 2 (`x^*`) global optimality across all `x ≥ 0` and non-uniqueness -/

/-- Optimal 4-period action vector `a = (2, 8, 6, 0)` for the Table 2 capacity arrangement `x^*`. -/
def illustrativeOptAction : Fin 4 → ℝ := ![2, 8, 6, 0]

/-- Exact linear capacity reservation cost of `illustrativeOptCap` (`x^*`):
`8 * 4.46 = 35.68 = 892 / 25`. -/
theorem linearReservationCost_illustrativeOptCap :
    linearReservationCost illustrativeResCost illustrativeOptCap = 892 / 25 := by
  rw [linearReservationCost_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, Fin.isValue, illustrativeResCost, illustrativeOptCap]; norm_num

private lemma opt_witness_traj_states :
    illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction 0 =
        ⟨fun _ ↦ 0, fun _ ↦ 8⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction 1 =
        ⟨fun _ ↦ 6, fun _ ↦ 2⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction 2 =
        ⟨fun _ ↦ 6, fun _ ↦ 2⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction 3 =
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩ ∧
      illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction 4 =
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩ := by
  have ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ :=
    trajectory_coords illustrativeInitStateEight illustrativeOptAction
  have hse : illustrativeInitStateEight.entry 0 = 0 := rfl
  have hsy : illustrativeInitStateEight.exit 0 = 8 := rfl
  have ha0 : illustrativeOptAction 0 = 2 := rfl; have ha1 : illustrativeOptAction 1 = 8 := rfl
  have ha2 : illustrativeOptAction 2 = 6 := rfl; have ha3 : illustrativeOptAction 3 = 0 := rfl
  refine ⟨state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith),
    state_eq_of_coords (by linarith) (by linarith)⟩

private lemma opt_witness_feasible_of_ge {x : Fin 2 → Fin 4 → ℝ}
    (hx : ∀ t : Fin 4, illustrativeOptAction t ≤ x 0 t + x 1 t) :
    IsFeasibleIllustrativePlan x illustrativeInitStateEight illustrativeOptAction := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := opt_witness_traj_states
  exact plan_feasible_of_states h0 h1 h2 h3 h4
    ⟨by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction], hx 0,
      by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction]⟩
    ⟨by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction], hx 1,
      by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction]⟩
    ⟨by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction], hx 2,
      by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction]⟩
    ⟨by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction], hx 3,
      by norm_num [illustrativeOptAction], by norm_num [illustrativeOptAction]⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Feasibility of `(s₁ = (0, 8), a = (2, 8, 6, 0))` under Table 2 capacities `x^*`. -/
theorem illustrative_xStar_witness_feasible :
    IsFeasibleIllustrativePlan illustrativeOptCap illustrativeInitStateEight
      illustrativeOptAction := by
  refine opt_witness_feasible_of_ge fun t ↦ ?_
  fin_cases t <;> norm_num [illustrativeOptAction, illustrativeOptCap]

/-- Exact operational cost `403.52 = 10088 / 25` of `(s₁ = (0, 8), a = (2, 8, 6, 0))` under
`x^*` with `wStrat = 2.94`. -/
theorem illustrative_xStar_witness_opCost :
    illustrativeOpCost illustrativeStratExecCostCap illustrativeOptCap illustrativeInitStateEight
      illustrativeOptAction = 10088 / 25 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := opt_witness_traj_states
  have hfeas := illustrative_xStar_witness_feasible
  have hw : ∀ t : Fin 4, illustrativeStratExecCostCap ≤ illustrativeSpotCost t := fun t ↦ by
    fin_cases t <;> norm_num [illustrativeStratExecCostCap, illustrativeSpotCost]
  rw [illustrativeOpCost_expand, h0, h1, h2, h3, h4,
    eval_minExec_le 0 h0 illustrativeOptCap_nonneg hfeas (hw 0),
    eval_minExec_le 1 h1 illustrativeOptCap_nonneg hfeas (hw 1),
    eval_minExec_le 2 h2 illustrativeOptCap_nonneg hfeas (hw 2),
    eval_minExec_le 3 h3 illustrativeOptCap_nonneg hfeas (hw 3),
    eval_single_holding, eval_single_holding, eval_single_holding, eval_single_standard_holding]
  norm_num [illustrativeStratExecCostCap, illustrativeSpotCost, illustrativeOptCap,
    illustrativeOptAction, posPart_def, negPart_def]

/-- Exact total cost `439.2 = 2196 / 5` of `(s₁ = (0, 8), a = (2, 8, 6, 0))` under Table 2
capacities `x^*` with `wStrat = 2.94` (matching Section 5.2.2 and Table 3). -/
theorem illustrative_xStar_witness_totalCost :
    illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCap illustrativeInitStateEight
      illustrativeOptAction = 2196 / 5 := by
  rw [illustrativeTotalCost_def, illustrative_xStar_witness_opCost,
    linearReservationCost_illustrativeOptCap]; norm_num

/-- Cost-per-TEU under `x^*` for the 40-TEU total scenario volume `(q + d = 16 + 24 = 40)` equals
`10.98 = 549 / 50` (\$/TEU), matching Table 3. -/
theorem illustrative_xStar_cost_per_teu :
    illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCap illustrativeInitStateEight
      illustrativeOptAction / 40 = 549 / 50 := by
  rw [illustrative_xStar_witness_totalCost]; norm_num

/-- Exact relative cost reduction from `x^0` (`557.22`) to `x^*` (`439.2`) lies strictly between
`21.1%` and `21.2%` (`1967 / 9287 ≈ 0.2118`, matching the reported `21.2%` reduction). -/
theorem illustrative_cost_reduction_bounds :
    211 / 1000 <
        (illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap
            illustrativeInitStateSix illustrativeInitOptAction -
          illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCap
            illustrativeInitStateEight illustrativeOptAction) /
          illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap
            illustrativeInitStateSix illustrativeInitOptAction ∧
      (illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap
          illustrativeInitStateSix illustrativeInitOptAction -
        illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCap
          illustrativeInitStateEight illustrativeOptAction) /
        illustrativeTotalCost illustrativeStratExecCostCap illustrativeInitCap
          illustrativeInitStateSix illustrativeInitOptAction <
        212 / 1000 := by
  rw [illustrative_x0_cap_witness_totalCost, illustrative_xStar_witness_totalCost]
  constructor <;> norm_num

private lemma effective_unit_cost_lb (t : Fin 4) {x : Fin 2 → Fin 4 → ℝ}
    {s : State (Fin 1) (Fin 1)} {a : ℝ}
    (hfeas : ∃ alloc, IsFeasibleAllocation illustrativeLanes (fun k ↦ x k t) s
      (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a alloc) :
    min (illustrativeStratExecCostCap + illustrativeResCost 0 t) (illustrativeSpotCost t) * a ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost illustrativeStratExecCostCap t)
        (fun k ↦ x k t) s (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a +
        illustrativeResCost 0 t * x 0 t := by
  have hv0 : 0 ≤ illustrativeResCost 0 t := by fin_cases t <;> norm_num [illustrativeResCost]
  have hle : min (illustrativeStratExecCostCap + illustrativeResCost 0 t)
      (illustrativeSpotCost t) * a - illustrativeResCost 0 t * x 0 t ≤
      minExecutionCost illustrativeLanes (illustrativeExecCost illustrativeStratExecCostCap t)
        (fun k ↦ x k t) s (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) a := by
    refine le_minExecutionCost_of_forall_le hfeas fun alloc halloc ↦ ?_
    have hvol := halloc.1; have hcap0 := halloc.2.1 0
    rw [Fin.sum_univ_two, illustrativeLanes_def, illustrativeLanes_def, Finset.sum_singleton,
      Finset.sum_singleton] at hvol
    rw [illustrativeLanes_def, Finset.sum_singleton] at hcap0
    have hnn0 := halloc.2.2.2.2 0 (0, 0) (Finset.mem_singleton_self _)
    have hnn1 := halloc.2.2.2.2 1 (0, 0) (Finset.mem_singleton_self _)
    have hcost : executionCost illustrativeLanes
        (illustrativeExecCost illustrativeStratExecCostCap t) alloc =
        illustrativeStratExecCostCap * alloc 0 (0, 0) +
          illustrativeSpotCost t * alloc 1 (0, 0) := by
      rw [executionCost_def, Fin.sum_univ_two, illustrativeLanes_def, illustrativeLanes_def,
        Finset.sum_singleton, Finset.sum_singleton]
      simp [illustrativeExecCost]
    rw [hcost]
    have hres := mul_le_mul_of_nonneg_left hcap0 hv0
    have hm0 := mul_le_mul_of_nonneg_right
      (min_le_left (illustrativeStratExecCostCap + illustrativeResCost 0 t)
        (illustrativeSpotCost t)) hnn0
    have hm1 := mul_le_mul_of_nonneg_right
      (min_le_right (illustrativeStratExecCostCap + illustrativeResCost 0 t)
        (illustrativeSpotCost t)) hnn1
    have hmul_a : min (illustrativeStratExecCostCap + illustrativeResCost 0 t)
        (illustrativeSpotCost t) * a =
        min (illustrativeStratExecCostCap + illustrativeResCost 0 t) (illustrativeSpotCost t) *
            alloc 0 (0, 0) +
          min (illustrativeStratExecCostCap + illustrativeResCost 0 t) (illustrativeSpotCost t) *
            alloc 1 (0, 0) := by rw [← mul_add, hvol]
    linarith
  linarith

/-- Global continuous optimality of the Table 2 capacity strategy `x^*` across ALL nonnegative
capacity schedules `x : Fin 2 → Fin 4 → ℝ`, ALL real initial states `s₁`, and ALL feasible real
action trajectories `a`: every feasible triple `(x, s₁, a)` with `x ≥ 0` has total cost at least
`439.2 = 2196 / 5`, which is attained by `x^*` at `(s₁ = (0, 8), a = (2, 8, 6, 0))`. This
conclusively resolves the open optimality question noted in Section 5.2.2 (line 523). -/
theorem illustrative_xStar_globally_optimal {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {a : Fin 4 → ℝ}
    (hx : ∀ k t, 0 ≤ x k t) (hfeas : IsFeasibleIllustrativePlan x s₁ a) :
    2196 / 5 ≤ illustrativeTotalCost illustrativeStratExecCostCap x s₁ a := by
  rw [illustrativeTotalCost_def, linearReservationCost_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, Fin.isValue]
  have hv1 : ∀ t : Fin 4, illustrativeResCost 1 t = 0 := fun t ↦ by fin_cases t <;> rfl
  simp only [hv1, zero_mul, add_zero]
  obtain ⟨e0, y0, e1, y1, e2, y2, e3, y3, e4, y4⟩ := trajectory_coords s₁ a
  have heff : ∀ (t : Fin 4) (eff : ℝ),
      min (illustrativeStratExecCostCap + illustrativeResCost 0 t) (illustrativeSpotCost t) = eff →
      eff * a t - illustrativeResCost 0 t * x 0 t ≤
        minExecutionCost illustrativeLanes (illustrativeExecCost illustrativeStratExecCostCap t)
          (fun k ↦ x k t) (illustrativeTrajectoryStates s₁ a t.castSucc)
          (illustrativeFlows t).inflow (fun _ ↦ illustrativeExitUpper) (a t) := fun t eff hm ↦ by
    have h := effective_unit_cost_lb t (exists_feasibleAllocation_of_illustrativePlan hx hfeas t)
    rw [hm] at h; linarith
  have hdual := illustrativeOpCost_dual_lb (wStrat := illustrativeStratExecCostCap) (x := x)
    (s₁ := s₁) (a := a) (m2 := 12) (m3 := -18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (heff 0 7
      (by norm_num [illustrativeStratExecCostCap, illustrativeResCost, illustrativeSpotCost]))
    (heff 1 (37 / 5)
      (by norm_num [illustrativeStratExecCostCap, illustrativeResCost, illustrativeSpotCost]))
    (heff 2 7
      (by norm_num [illustrativeStratExecCostCap, illustrativeResCost, illustrativeSpotCost]))
    (heff 3 (316 / 25)
      (by norm_num [illustrativeStratExecCostCap, illustrativeResCost, illustrativeSpotCost]))
  have ha0_exit : a 0 ≤ 10 - (illustrativeTrajectoryStates s₁ a 0).exit 0 := (hfeas.1 0).2.2.2.2
  have ha1_exit : a 1 ≤ 10 - (illustrativeTrajectoryStates s₁ a 1).exit 0 := (hfeas.1 1).2.2.2.2
  have he0_nn := (hfeas.2 0).1; have he3_nn := (hfeas.2 3).1; have he4_nn := (hfeas.2 4).1
  linarith

/-- Non-uniqueness of the globally optimal Table 2 capacity strategy `x^*`:
`illustrativeOptCapAlt` (which raises the free spot-carrier capacity to `10` in all periods while
keeping all entries in `[0, 10]`) is distinct from `illustrativeOptCap`, admits the same feasible
trajectory `(s₁ = (0, 8), a = (2, 8, 6, 0))`, and attains the exact same global minimum total cost
`439.2 = 2196 / 5`. -/
theorem illustrative_xStar_not_unique :
    illustrativeOptCapAlt ≠ illustrativeOptCap ∧
      (∀ k t, 0 ≤ illustrativeOptCapAlt k t ∧ illustrativeOptCapAlt k t ≤ 10) ∧
      IsFeasibleIllustrativePlan illustrativeOptCapAlt illustrativeInitStateEight
        illustrativeOptAction ∧
      illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCapAlt
        illustrativeInitStateEight illustrativeOptAction = 2196 / 5 := by
  have hne : illustrativeOptCapAlt ≠ illustrativeOptCap := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [illustrativeOptCapAlt, illustrativeOptCap] at h10
  have hbounds : ∀ k t, 0 ≤ illustrativeOptCapAlt k t ∧ illustrativeOptCapAlt k t ≤ 10 := by
    intro k t; fin_cases k <;> fin_cases t <;> norm_num [illustrativeOptCapAlt]
  have hfeasAlt : IsFeasibleIllustrativePlan illustrativeOptCapAlt illustrativeInitStateEight
      illustrativeOptAction :=
    opt_witness_feasible_of_ge fun t ↦ by fin_cases t <;>
      norm_num [illustrativeOptAction, illustrativeOptCapAlt]
  have hresAlt : linearReservationCost illustrativeResCost illustrativeOptCapAlt = 892 / 25 := by
    rw [linearReservationCost_def, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Fin.isValue, illustrativeResCost, illustrativeOptCapAlt]
    norm_num
  have hge : 2196 / 5 ≤ illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCapAlt
      illustrativeInitStateEight illustrativeOptAction :=
    illustrative_xStar_globally_optimal illustrativeOptCapAlt_nonneg hfeasAlt
  have hle : illustrativeTotalCost illustrativeStratExecCostCap illustrativeOptCapAlt
      illustrativeInitStateEight illustrativeOptAction ≤ 2196 / 5 := by
    rw [← illustrative_xStar_witness_totalCost, illustrativeTotalCost_def,
      illustrativeTotalCost_def, hresAlt, linearReservationCost_illustrativeOptCap,
      illustrativeOpCost_def, illustrativeOpCost_def]
    have hcap_le :
        ∀ t : Fin 4, ∀ k : Fin 2, illustrativeOptCap k t ≤ illustrativeOptCapAlt k t := by
      intro t k; fin_cases t <;> fin_cases k <;>
        norm_num [illustrativeOptCap, illustrativeOptCapAlt]
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin 4))) ↦
      immediateCost_antitone_cap (fun _ ↦ linearEntryHolding illustrativeEntryHoldingCost)
        (fun _ ↦ piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost)
        (illustrativeExecCost illustrativeStratExecCostCap t) (hcap_le t)
        (exists_feasibleAllocation_of_illustrativePlan illustrativeOptCap_nonneg
          illustrative_xStar_witness_feasible t)
    linarith
  exact ⟨hne, hbounds, hfeasAlt, le_antisymm hle hge⟩

/-! ### 7. Terminal-value negative-part sign convention (line 475) -/

/-- Formal verification of the terminal-value sign typo at Section 5.2.1 (line 475):
for the backorder terminal state `s₅ = (0, -10)` with `α = (15, 12, 24)`:
- Substituting the literal line-475 expression `s⁻ = min(s, 0)` into
  `-(15 * s₁ + 12 * max(s₂, 0) + 24 * min(s₂, 0))` yields `+240` (rewarding backorders).
- Using `negPart s₂ = -min(s₂, 0)` from Section 4.1 gives `-standardHoldingCost ... s₅ = -240`
  (penalizing backorders), which is required for the reported total costs `557.22` and `439.2`. -/
theorem erratum_terminal_negPart_sign :
    let s₅ : State (Fin 1) (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ -10⟩
    (-(illustrativeEntryHoldingCost * s₅.entry 0 +
        illustrativeExitHoldingCost * max (s₅.exit 0) 0 +
        illustrativeBackorderCost * min (s₅.exit 0) 0) = 240) ∧
      (-standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
        (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost) s₅ = -240) := by
  constructor
  · norm_num [illustrativeEntryHoldingCost, illustrativeExitHoldingCost, illustrativeBackorderCost]
  · rw [eval_single_standard_holding]
    norm_num [posPart_def, negPart_def]

/-! ### 8. Bridge to multistage program and strategic capacity objective -/

/-- `DrayageScenario` representation of the Section 5.2 4-period illustrative instance with
strategic execution rate `wStrat`. -/
def illustrativeScenario (wStrat : ℝ) : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 4 where
  flows := illustrativeFlows
  lanes := illustrativeLanes
  execCost := illustrativeExecCost wStrat
  entryHolding _ := linearEntryHolding illustrativeEntryHoldingCost
  exitHolding _ := piecewiseExitHolding illustrativeExitHoldingCost illustrativeBackorderCost
  termCost := standardHoldingCost (fun _ ↦ illustrativeEntryHoldingCost)
    (fun _ ↦ illustrativeExitHoldingCost) (fun _ ↦ illustrativeBackorderCost)
  entryCap _ := illustrativeEntryCap
  exitLower _ := illustrativeExitLower
  exitUpper _ := illustrativeExitUpper
  maxVol := illustrativeMaxVol

private lemma illustrativeScenario_states_eq (wStrat : ℝ) (s₁ : State (Fin 1) (Fin 1))
    (allocs : Fin 4 → Fin 2 → Fin 1 × Fin 1 → ℝ) (r : Fin 5) :
    multistageStates s₁ (illustrativeScenario wStrat).flows (illustrativeScenario wStrat).lanes
        allocs r =
      illustrativeTrajectoryStates s₁ (fun t ↦ allocs t 0 (0, 0) + allocs t 1 (0, 0)) r := by
  induction r using Fin.induction with
  | zero => rw [multistageStates_zero, illustrativeTrajectoryStates_zero]
  | succ t ih =>
    rw [multistageStates_succ, illustrativeTrajectoryStates_succ, ih]
    have hagg : aggregateLaneFlow (illustrativeScenario wStrat).lanes (allocs t) =
        fun _ ↦ allocs t 0 (0, 0) + allocs t 1 (0, 0) := by
      ext ⟨i, j⟩
      rw [aggregateLaneFlow_apply, Fin.sum_univ_two, Subsingleton.elim i 0, Subsingleton.elim j 0,
        restrictToLanes_apply, restrictToLanes_apply]
      simp [illustrativeScenario, illustrativeLanes_def]
    rw [hagg]; rfl

/-- Any feasible multistage carrier-lane plan `allocs` for `illustrativeScenario wStrat` induces a
feasible aggregate-volume plan `a t = allocs t 0 (0, 0) + allocs t 1 (0, 0)` satisfying
`IsFeasibleIllustrativePlan x s₁ a` with `illustrativeOpCost wStrat x s₁ a` at most
`multistageOperationalCost (illustrativeScenario wStrat) s₁ allocs`. -/
theorem illustrative_multistage_to_plan {wStrat : ℝ} {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} {allocs : Fin 4 → Fin 2 → Fin 1 × Fin 1 → ℝ}
    (hfeas : IsFeasibleMultistagePlan (illustrativeScenario wStrat) s₁ x allocs) :
    let a : Fin 4 → ℝ := fun t ↦ allocs t 0 (0, 0) + allocs t 1 (0, 0)
    IsFeasibleIllustrativePlan x s₁ a ∧
      illustrativeOpCost wStrat x s₁ a ≤
        multistageOperationalCost (illustrativeScenario wStrat) s₁ allocs := by
  intro a
  rw [isFeasibleMultistagePlan_iff] at hfeas
  have hst := illustrativeScenario_states_eq wStrat s₁ allocs
  have hvol : ∀ t : Fin 4, ∑ k : Fin 2, ∑ p ∈ illustrativeLanes k, allocs t k p = a t := fun t ↦ by
    rw [Fin.sum_univ_two, illustrativeLanes_def, illustrativeLanes_def, Finset.sum_singleton,
      Finset.sum_singleton]
  have hall' : ∀ t : Fin 4, IsFeasibleAllocation illustrativeLanes (fun k ↦ x k t)
      (illustrativeTrajectoryStates s₁ a t.castSucc) (illustrativeFlows t).inflow
      (fun _ ↦ illustrativeExitUpper) (a t) (allocs t) := fun t ↦ by
    have h1 := (hfeas.1 t).1
    dsimp [illustrativeScenario] at h1 ⊢
    rw [show multistageStates s₁ illustrativeFlows illustrativeLanes allocs t.castSucc =
        illustrativeTrajectoryStates s₁ a t.castSucc from hst t.castSucc, hvol t] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [isFeasibleIllustrativePlan_def]
    refine ⟨fun t ↦ ?_, fun r ↦ ?_⟩
    · have hfrom := (hall' t).2.2.1 0
      have hto := (hall' t).2.2.2.1 0
      rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique] at hfrom hto
      simp only [Fin.default_eq_zero, Fin.isValue, restrictToLanes_apply, illustrativeLanes_def,
        Finset.mem_singleton, ↓reduceIte] at hfrom hto
      exact ⟨(hall' t).vol_nonneg, by simpa [illustrativeScenario, hvol t] using (hfeas.1 t).2,
        by simpa [Fin.sum_univ_two] using (hall' t).vol_le_sum_cap, hfrom, hto⟩
    · have hb := hfeas.2 r; rw [hst r, isStateInBounds_iff] at hb
      exact ⟨(hb.1 0).1, (hb.1 0).2, (hb.2 0).1, (hb.2 0).2⟩
  · rw [illustrativeOpCost_def, multistageOperationalCost_def]
    refine add_le_add (Finset.sum_le_sum fun t _ ↦ ?_) (le_of_eq ?_)
    · rw [immediateCost_def, hst t.castSucc]
      exact add_le_add_right (minExecutionCost_le_of_feasible _ (hall' t)) _
    · rw [hst (Fin.last 4)]; rfl

/-- Explicit carrier-lane multistage allocation attaining global optimality (`403.52` operational
cost, `439.2` total cost) for Table 2's `x^*`: carrier `0` carries `(0, 8, 0, 0)` and spot carrier
`1` carries `(2, 0, 6, 0)`. -/
def illustrativeOptAllocs : Fin 4 → Fin 2 → Fin 1 × Fin 1 → ℝ
  | 0, 1, _ => 2 | 1, 0, _ => 8 | 2, 1, _ => 6 | _, _, _ => 0

private lemma illustrativeOptAllocs_states (wStrat : ℝ) (r : Fin 5) :
    multistageStates illustrativeInitStateEight (illustrativeScenario wStrat).flows
      (illustrativeScenario wStrat).lanes illustrativeOptAllocs r =
      illustrativeTrajectoryStates illustrativeInitStateEight illustrativeOptAction r := by
  rw [illustrativeScenario_states_eq]
  congr 1; ext t; fin_cases t <;> norm_num [illustrativeOptAllocs, illustrativeOptAction]

private lemma illustrativeOptAllocs_feasible (wStrat : ℝ) {x : Fin 2 → Fin 4 → ℝ}
    (hx : ∀ k t, illustrativeOptAllocs t k (0, 0) ≤ x k t) :
    IsFeasibleMultistagePlan (illustrativeScenario wStrat) illustrativeInitStateEight x
      illustrativeOptAllocs := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := opt_witness_traj_states
  have hst := illustrativeOptAllocs_states wStrat
  rw [isFeasibleMultistagePlan_iff]
  refine ⟨fun t ↦ ?_, fun r ↦ ?_⟩
  · have htot : ∑ k : Fin 2, ∑ p ∈ (illustrativeScenario wStrat).lanes k,
        illustrativeOptAllocs t k p = illustrativeOptAction t := by
      rw [Fin.sum_univ_two]
      simp only [illustrativeScenario, illustrativeLanes_def, Finset.sum_singleton]
      fin_cases t <;> norm_num [illustrativeOptAllocs, illustrativeOptAction]
    constructor
    · rw [isFeasibleAllocation_iff_ite, htot, hst t.castSucc]
      refine ⟨rfl, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k ⟨i, j⟩ _ ↦ ?_⟩
      · simpa [illustrativeScenario, illustrativeLanes_def] using hx k t
      · rw [Subsingleton.elim i 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        fin_cases t <;> simp [h0, h1, h2, h3, illustrativeScenario, illustrativeLanes_def,
          illustrativeOptAllocs, illustrativeFlows, illustrativeInflow]; norm_num
      · rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        fin_cases t <;> simp [h0, h1, h2, h3, illustrativeScenario, illustrativeLanes_def,
          illustrativeOptAllocs, illustrativeExitUpper] <;> norm_num
      · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        fin_cases t <;> fin_cases k <;> norm_num [illustrativeOptAllocs]
    · rw [htot]; fin_cases t <;>
        norm_num [illustrativeOptAction, illustrativeScenario, illustrativeMaxVol]
  · rw [hst r, isStateInBounds_iff]
    fin_cases r <;> simp [h0, h1, h2, h3, h4, illustrativeScenario, illustrativeEntryCap,
      illustrativeExitLower, illustrativeExitUpper] <;> norm_num

private lemma illustrativeOptAllocs_opCost :
    multistageOperationalCost (illustrativeScenario illustrativeStratExecCostCap)
      illustrativeInitStateEight illustrativeOptAllocs = 10088 / 25 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := opt_witness_traj_states
  have hst := illustrativeOptAllocs_states illustrativeStratExecCostCap
  rw [multistageOperationalCost_def, Fin.sum_univ_four]
  have hs0 := hst 0; have hs1 := hst 1; have hs2 := hst 2; have hs3 := hst 3
  have hs4 := hst 4; simp only [Fin.isValue] at hs0 hs1 hs2 hs3 hs4 h0 h1 h2 h3 h4
  change (totalHoldingCost _ _ (multistageStates _ _ _ _ 0) + _) +
    (totalHoldingCost _ _ (multistageStates _ _ _ _ 1) + _) +
    (totalHoldingCost _ _ (multistageStates _ _ _ _ 2) + _) +
    (totalHoldingCost _ _ (multistageStates _ _ _ _ 3) + _) +
    standardHoldingCost _ _ _ (multistageStates _ _ _ _ 4) = _
  rw [hs0, hs1, hs2, hs3, hs4, h0, h1, h2, h3, h4]
  have hexec : ∀ t : Fin 4, executionCost (illustrativeScenario illustrativeStratExecCostCap).lanes
        ((illustrativeScenario illustrativeStratExecCostCap).execCost t)
        (illustrativeOptAllocs t) =
        illustrativeStratExecCostCap * illustrativeOptAllocs t 0 (0, 0) +
          illustrativeSpotCost t * illustrativeOptAllocs t 1 (0, 0) := fun t ↦ by
    rw [executionCost_def, Fin.sum_univ_two]
    simp [illustrativeScenario, illustrativeLanes_def, illustrativeExecCost]
  rw [hexec 0, hexec 1, hexec 2, hexec 3]
  dsimp only [illustrativeScenario]
  rw [eval_single_holding 0 8, eval_single_holding 6 2, eval_single_holding 0 0,
    eval_single_standard_holding]
  norm_num [illustrativeStratExecCostCap, illustrativeSpotCost, illustrativeOptAllocs,
    posPart_def, negPart_def]

/-- Upper bound `V_1^*(s_1, x) - v(x) ≤ -439.2` on `strategicCapacityObjective` across all
nonnegative capacity schedules `x ≥ 0` and all initial states `s₁` admitting a feasible multistage
plan for `illustrativeScenario illustrativeStratExecCostCap`. -/
theorem illustrative_strategicCapacityObjective_le {x : Fin 2 → Fin 4 → ℝ}
    {s₁ : State (Fin 1) (Fin 1)} (hx : ∀ k t, 0 ≤ x k t)
    (hfeas : ∃ allocs, IsFeasibleMultistagePlan
      (illustrativeScenario illustrativeStratExecCostCap) s₁ x allocs) :
    strategicCapacityObjective (illustrativeScenario illustrativeStratExecCostCap)
      (linearReservationCost illustrativeResCost) s₁ x ≤ -(2196 / 5) := by
  rw [strategicCapacityObjective_def]
  refine sub_le_iff_le_add.mpr (multistageOptimalValue_le_of_forall_le hfeas fun allocs ha ↦ ?_)
  obtain ⟨hplan, _⟩ := illustrative_multistage_to_plan ha
  have hopt := illustrative_xStar_globally_optimal hx hplan
  rw [illustrativeTotalCost_def] at hopt; linarith

/-- Upper bound `V_1^*(x) - v(x) ≤ -439.2` on `maxInitStateObjective` across all nonnegative
capacity schedules `x ≥ 0` admitting at least one feasible `(s₁, allocs)` with `s₁` in the state
box. -/
theorem illustrative_maxInitStateObjective_le {x : Fin 2 → Fin 4 → ℝ} (hx : ∀ k t, 0 ≤ x k t)
    (hfeas : ∃ s₁ ∈ stateBoundsSet (fun _ : Fin 1 ↦ illustrativeEntryCap)
      (fun _ : Fin 1 ↦ illustrativeExitLower) (fun _ : Fin 1 ↦ illustrativeExitUpper),
      ∃ allocs, IsFeasibleMultistagePlan
        (illustrativeScenario illustrativeStratExecCostCap) s₁ x allocs) :
    maxInitStateObjective (illustrativeScenario illustrativeStratExecCostCap)
      (stateBoundsSet (fun _ : Fin 1 ↦ illustrativeEntryCap)
        (fun _ : Fin 1 ↦ illustrativeExitLower) (fun _ : Fin 1 ↦ illustrativeExitUpper))
      (linearReservationCost illustrativeResCost) x ≤ -(2196 / 5) := by
  rw [maxInitStateObjective_def, maxInitStateValue_def]
  obtain ⟨s₀, hs₀, a₀, ha₀⟩ := hfeas
  refine sub_le_iff_le_add.mpr (csSup_le ⟨_, s₀, ⟨hs₀, a₀, ha₀⟩, rfl⟩ ?_)
  rintro _ ⟨s₁, ⟨_, hfs₁⟩, rfl⟩
  have hst := illustrative_strategicCapacityObjective_le hx hfs₁
  rw [strategicCapacityObjective_def] at hst; linarith

/-- Exact global optimality and non-uniqueness of `maxInitStateObjective` on
`illustrativeScenario`: both `illustrativeOptCap` (`x^*`) and `illustrativeOptCapAlt` (`x^{alt}`)
attain `maxInitStateObjective ... = -439.2 = -(2196 / 5)`. -/
theorem illustrative_maxInitStateObjective_eq_opt :
    let S := stateBoundsSet (fun _ : Fin 1 ↦ illustrativeEntryCap)
      (fun _ : Fin 1 ↦ illustrativeExitLower) (fun _ : Fin 1 ↦ illustrativeExitUpper)
    let sc := illustrativeScenario illustrativeStratExecCostCap
    let v := linearReservationCost illustrativeResCost
    maxInitStateObjective sc S v illustrativeOptCap = -(2196 / 5) ∧
      maxInitStateObjective sc S v illustrativeOptCapAlt = -(2196 / 5) := by
  intro S sc v
  have hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i) := fun _ ↦ convexOn_linearEntryHolding _
  have hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j) := fun _ ↦
    convexOn_piecewiseExitHolding (by norm_num [illustrativeExitHoldingCost])
      (by norm_num [illustrativeBackorderCost])
  have hterm : ConvexOn ℝ Set.univ sc.termCost := convexOn_standardHoldingCost _
    (fun _ ↦ by norm_num [illustrativeExitHoldingCost])
    (fun _ ↦ by norm_num [illustrativeBackorderCost])
  have hs8 : illustrativeInitStateEight ∈ S := by
    rw [mem_stateBoundsSet_iff, isStateInBounds_iff]
    exact ⟨fun _ ↦ ⟨by norm_num [illustrativeInitStateEight],
      by norm_num [illustrativeInitStateEight, illustrativeEntryCap]⟩,
      fun _ ↦ ⟨by norm_num [illustrativeInitStateEight, illustrativeExitLower],
        by norm_num [illustrativeInitStateEight, illustrativeExitUpper]⟩⟩
  have hfeasStar : IsFeasibleMultistagePlan sc illustrativeInitStateEight illustrativeOptCap
      illustrativeOptAllocs := illustrativeOptAllocs_feasible illustrativeStratExecCostCap fun k t ↦
    by fin_cases k <;> fin_cases t <;> norm_num [illustrativeOptAllocs, illustrativeOptCap]
  have hfeasAlt : IsFeasibleMultistagePlan sc illustrativeInitStateEight illustrativeOptCapAlt
      illustrativeOptAllocs := illustrativeOptAllocs_feasible illustrativeStratExecCostCap fun k t ↦
    by fin_cases k <;> fin_cases t <;> norm_num [illustrativeOptAllocs, illustrativeOptCapAlt]
  have hresAlt : v illustrativeOptCapAlt = 892 / 25 := by
    dsimp [v]; rw [linearReservationCost_def, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Fin.isValue, illustrativeResCost, illustrativeOptCapAlt]; norm_num
  have hval_ge : ∀ {x : Fin 2 → Fin 4 → ℝ},
      IsFeasibleMultistagePlan sc illustrativeInitStateEight x illustrativeOptAllocs →
      v x = 892 / 25 → -(2196 / 5) ≤ maxInitStateObjective sc S v x := by
    intro x hfx hres
    rw [maxInitStateObjective_def, maxInitStateValue_def]
    have hV_ge : -(10088 / 25) ≤ multistageOptimalValue sc illustrativeInitStateEight x := by
      have h := neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm hfx
      rwa [illustrativeOptAllocs_opCost] at h
    have hsup_ge : multistageOptimalValue sc illustrativeInitStateEight x ≤
        sSup ((fun s₁ ↦ multistageOptimalValue sc s₁ x) ''
          {s₁ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs}) :=
      le_csSup (bddAbove_image_maxInitStateValue sc S x hhI hhJ hterm)
        ⟨illustrativeInitStateEight, ⟨hs8, illustrativeOptAllocs, hfx⟩, rfl⟩
    linarith
  exact ⟨le_antisymm (illustrative_maxInitStateObjective_le illustrativeOptCap_nonneg
      ⟨illustrativeInitStateEight, hs8, illustrativeOptAllocs, hfeasStar⟩)
      (hval_ge hfeasStar linearReservationCost_illustrativeOptCap),
    le_antisymm (illustrative_maxInitStateObjective_le illustrativeOptCapAlt_nonneg
      ⟨illustrativeInitStateEight, hs8, illustrativeOptAllocs, hfeasAlt⟩)
      (hval_ge hfeasAlt hresAlt)⟩

end Papers.arxiv_2505_01808.DrayageProcurement

end
