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

public import Mathlib.Topology.Constructions
public import Papers.arxiv_2505_01808.DynamicsAndContracts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Immediate Operational Cost, Carrier-Lane Allocation LP, and Joint Convexity

This module formalizes the single-period immediate operational cost and carrier-lane volume
allocation linear program for drayage procurement under a portfolio contract, together with
compactness, attainment of the minimum execution cost, capacity antitonicity, joint convexity in
state, aggregate volume, and reserved capacities, the closed-form single-lane two-carrier
merit-order execution cost formula, and a concrete multi-lane witness.

## Main declarations

- **Carrier-lane allocation feasible set & lane-aggregate map**:
  `DrayageProcurement.IsFeasibleAllocation`, `DrayageProcurement.isFeasibleAllocation_def`,
  `DrayageProcurement.isFeasibleAllocation_iff`, `DrayageProcurement.IsSupportedOnLanes`,
  `DrayageProcurement.restrictToLanes`, `DrayageProcurement.aggregateLaneFlow`,
  `DrayageProcurement.laneAllocationTotal_aggregateLaneFlow`,
  `DrayageProcurement.feasibleAllocSupportSet`,
  `DrayageProcurement.isClosed_feasibleAllocSupportSet`,
  `DrayageProcurement.isCompact_feasibleAllocSupportSet`.
- **Execution cost, compactness attainment & capacity antitonicity**:
  `DrayageProcurement.executionCost`, `DrayageProcurement.executionCost_def`,
  `DrayageProcurement.minExecutionCost`, `DrayageProcurement.minExecutionCost_def`,
  `DrayageProcurement.immediateCost`, `DrayageProcurement.immediateCost_def`,
  `DrayageProcurement.bddBelow_image_executionCost`,
  `DrayageProcurement.minExecutionCost_attained`,
  `DrayageProcurement.optimalLaneAllocation`, `DrayageProcurement.optimalLaneAllocation_spec`,
  `DrayageProcurement.minExecutionCost_le_of_feasible`,
  `DrayageProcurement.le_minExecutionCost_of_forall_le`,
  `DrayageProcurement.minExecutionCost_nonneg`,
  `DrayageProcurement.minExecutionCost_zero_vol`,
  `DrayageProcurement.minExecutionCost_antitone_cap`,
  `DrayageProcurement.immediateCost_antitone_cap`.
- **Joint convexity in `(x, s, A)`**:
  `DrayageProcurement.IsFeasibleAllocation.convex_comb`,
  `DrayageProcurement.convex_feasibleTriple`,
  `DrayageProcurement.minExecutionCost_convex_comb`,
  `DrayageProcurement.immediateCost_convex_comb`.
- **Closed-form single-lane two-carrier merit-order formula & `Fin 2` witness**:
  `DrayageProcurement.minExecutionCost_singleLane_twoCarriers_le`,
  `DrayageProcurement.minExecutionCost_singleLane_twoCarriers_ge`,
  `DrayageProcurement.minExecutionCost_singleLane_twoCarriers`,
  `DrayageProcurement.sampleTwoLanes`,
  `DrayageProcurement.sampleTwoLaneAlloc`,
  `DrayageProcurement.isFeasibleAllocation_sampleTwoLane`,
  `DrayageProcurement.sampleTwoLane_zero_infeasible`,
  `DrayageProcurement.minExecutionCost_sampleTwoLane`.

## Source correspondence

Formalizes Section 4.1 (`\label{sec:optops}`,
lines 311–326) of `draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### 1. Lane support and restriction -/

section LaneSupport

variable {I J K : Type*}

/-- An allocation array `alloc : K → I × J → ℝ` is supported on `lanes` if `alloc k p = 0`
whenever `p ∉ lanes k`. -/
def IsSupportedOnLanes (lanes : K → Finset (I × J)) (alloc : K → I × J → ℝ) : Prop :=
  ∀ k : K, ∀ p : I × J, p ∉ lanes k → alloc k p = 0

theorem isSupportedOnLanes_def (lanes : K → Finset (I × J)) (alloc : K → I × J → ℝ) :
    IsSupportedOnLanes lanes alloc = (∀ k : K, ∀ p : I × J, p ∉ lanes k → alloc k p = 0) :=
  rfl

@[simp, grind =]
theorem isSupportedOnLanes_iff {lanes : K → Finset (I × J)} {alloc : K → I × J → ℝ} :
    IsSupportedOnLanes lanes alloc ↔ ∀ k : K, ∀ p : I × J, p ∉ lanes k → alloc k p = 0 :=
  Iff.rfl

/-- Zero out entries of `alloc` outside `lanes k`, producing the canonical lane-supported
representative of `alloc`. -/
noncomputable def restrictToLanes (lanes : K → Finset (I × J))
    (alloc : K → I × J → ℝ) : K → I × J → ℝ :=
  fun k p ↦ Set.indicator (lanes k : Set (I × J)) (alloc k) p

theorem restrictToLanes_def (lanes : K → Finset (I × J)) (alloc : K → I × J → ℝ) :
    restrictToLanes lanes alloc =
      fun k p ↦ Set.indicator (lanes k : Set (I × J)) (alloc k) p :=
  rfl

@[simp]
theorem restrictToLanes_apply_of_mem {lanes : K → Finset (I × J)} (alloc : K → I × J → ℝ)
    {k : K} {p : I × J} (hp : p ∈ lanes k) :
    restrictToLanes lanes alloc k p = alloc k p :=
  Set.indicator_of_mem (Finset.mem_coe.mpr hp) (alloc k)

@[simp]
theorem restrictToLanes_apply_of_notMem {lanes : K → Finset (I × J)} (alloc : K → I × J → ℝ)
    {k : K} {p : I × J} (hp : p ∉ lanes k) :
    restrictToLanes lanes alloc k p = 0 :=
  Set.indicator_of_notMem (by simpa using hp) (alloc k)

/-- Pointwise `if`-expression characterization of `restrictToLanes` when `I` and `J` have
decidable equality. -/
theorem restrictToLanes_apply [DecidableEq I] [DecidableEq J] (lanes : K → Finset (I × J))
    (alloc : K → I × J → ℝ) (k : K) (p : I × J) :
    restrictToLanes lanes alloc k p = if p ∈ lanes k then alloc k p else 0 := by
  by_cases hp : p ∈ lanes k
  · simp [hp]
  · simp [hp]

/-- `restrictToLanes lanes alloc` is always supported on `lanes`. -/
theorem isSupportedOnLanes_restrictToLanes (lanes : K → Finset (I × J))
    (alloc : K → I × J → ℝ) :
    IsSupportedOnLanes lanes (restrictToLanes lanes alloc) :=
  fun _ _ hp ↦ restrictToLanes_apply_of_notMem alloc hp

private lemma continuous_eval_alloc (k : K) (p : I × J) :
    Continuous (fun alloc : K → I × J → ℝ ↦ alloc k p) :=
  (continuous_apply p).comp (continuous_apply k)

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert b s hbs ih =>
    have hb : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have hs : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))
    have hadd : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := hb.add hs
    simpa [Finset.sum_insert hbs] using hadd

private lemma continuous_restrictToLanes_eval (lanes : K → Finset (I × J)) (k : K) (p : I × J) :
    Continuous (fun alloc : K → I × J → ℝ ↦ restrictToLanes lanes alloc k p) := by
  by_cases hp : p ∈ lanes k
  · simpa [hp] using continuous_eval_alloc k p
  · simpa [hp] using continuous_const

end LaneSupport

/-! ### 2. Carrier-lane allocation feasible set and compactness -/

section FeasibleAllocation

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Feasibility of a carrier-lane volume allocation `alloc : K → I × J → ℝ` for lane coverage
`lanes : K → Finset (I × J)`, reserved carrier capacities `x : K → ℝ`, inventory state
`s : State I J`, exogenous entry inflows `q : I → ℝ`, exit-hub storage capacities
`exitCap : J → ℝ`, and aggregate drayage volume `A : ℝ`:
1. Total allocated volume across all carriers and their covered lanes equals `A`.
2. Each carrier's total allocated volume across its covered lanes is at most `x k`.
3. Total shipments out of each entry location `i` across carriers covering `(i, j)` are at most
   `s.entry i + q i`.
4. Total shipments into each exit location `j` across carriers covering `(i, j)` are at most
   `exitCap j - s.exit j`.
5. Every allocation variable on a covered lane `p ∈ lanes k` is nonnegative. -/
def IsFeasibleAllocation (lanes : K → Finset (I × J)) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) (alloc : K → I × J → ℝ) : Prop :=
  (∑ k : K, ∑ p ∈ lanes k, alloc k p = A) ∧
    (∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k) ∧
    (∀ i : I,
      (∑ k : K, ∑ j : J, restrictToLanes lanes alloc k (i, j)) ≤ s.entry i + q i) ∧
    (∀ j : J,
      (∑ k : K, ∑ i : I, restrictToLanes lanes alloc k (i, j)) ≤ exitCap j - s.exit j) ∧
    (∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p)

theorem isFeasibleAllocation_def (lanes : K → Finset (I × J)) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) (alloc : K → I × J → ℝ) :
    IsFeasibleAllocation lanes x s q exitCap A alloc =
      ((∑ k : K, ∑ p ∈ lanes k, alloc k p = A) ∧
        (∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k) ∧
        (∀ i : I,
          (∑ k : K, ∑ j : J, restrictToLanes lanes alloc k (i, j)) ≤ s.entry i + q i) ∧
        (∀ j : J,
          (∑ k : K, ∑ i : I, restrictToLanes lanes alloc k (i, j)) ≤
            exitCap j - s.exit j) ∧
        (∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p)) :=
  rfl

@[simp, grind =]
theorem isFeasibleAllocation_iff {lanes : K → Finset (I × J)} {x : K → ℝ} {s : State I J}
    {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ} :
    IsFeasibleAllocation lanes x s q exitCap A alloc ↔
      (∑ k : K, ∑ p ∈ lanes k, alloc k p = A) ∧
        (∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k) ∧
        (∀ i : I,
          (∑ k : K, ∑ j : J, restrictToLanes lanes alloc k (i, j)) ≤ s.entry i + q i) ∧
        (∀ j : J,
          (∑ k : K, ∑ i : I, restrictToLanes lanes alloc k (i, j)) ≤
            exitCap j - s.exit j) ∧
        (∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p) :=
  Iff.rfl

/-- Formulation of `IsFeasibleAllocation` using explicit `if (i, j) ∈ lanes k then ... else 0`
sums when `I` and `J` have decidable equality. -/
theorem isFeasibleAllocation_iff_ite [DecidableEq I] [DecidableEq J]
    {lanes : K → Finset (I × J)} {x : K → ℝ} {s : State I J}
    {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ} :
    IsFeasibleAllocation lanes x s q exitCap A alloc ↔
      (∑ k : K, ∑ p ∈ lanes k, alloc k p = A) ∧
        (∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k) ∧
        (∀ i : I,
          (∑ k : K, ∑ j : J, if (i, j) ∈ lanes k then alloc k (i, j) else 0) ≤
            s.entry i + q i) ∧
        (∀ j : J,
          (∑ k : K, ∑ i : I, if (i, j) ∈ lanes k then alloc k (i, j) else 0) ≤
            exitCap j - s.exit j) ∧
        (∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p) := by
  simp only [isFeasibleAllocation_iff, restrictToLanes_apply]

/-- Restricting an allocation to `lanes` is idempotent. -/
@[simp]
theorem restrictToLanes_idem {I' J' K' : Type*} (lanes : K' → Finset (I' × J'))
    (alloc : K' → I' × J' → ℝ) :
    restrictToLanes lanes (restrictToLanes lanes alloc) = restrictToLanes lanes alloc := by
  ext k p
  by_cases hp : p ∈ lanes k
  · simp [hp]
  · simp [hp]

/-- Restricting an allocation to `lanes` preserves `IsFeasibleAllocation` iff the original
allocation satisfies `IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_restrictToLanes_iff (lanes : K → Finset (I × J)) (x : K → ℝ)
    (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) (alloc : K → I × J → ℝ) :
    IsFeasibleAllocation lanes x s q exitCap A (restrictToLanes lanes alloc) ↔
      IsFeasibleAllocation lanes x s q exitCap A alloc := by
  have hsum : ∀ k : K, ∑ p ∈ lanes k, restrictToLanes lanes alloc k p =
      ∑ p ∈ lanes k, alloc k p :=
    fun k ↦ Finset.sum_congr rfl fun p hp ↦ restrictToLanes_apply_of_mem alloc hp
  simp only [isFeasibleAllocation_iff, hsum, restrictToLanes_idem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h k p hp ↦ ?_, fun h k p hp ↦ ?_⟩
  · simpa [hp] using h k p hp
  · simpa [hp] using h k p hp

/-- Aggregate lane flow `a_{i,j} = ∑_{k : K} restrictToLanes lanes alloc k (i, j)` summed across
all carriers serving lane `(i, j)`, connecting carrier-level allocations `alloc` to the lane-level
state transition `nextState`. -/
noncomputable def aggregateLaneFlow {I' J' K' : Type*} [Fintype K']
    (lanes : K' → Finset (I' × J')) (alloc : K' → I' × J' → ℝ) : I' × J' → ℝ :=
  fun p ↦ ∑ k : K', restrictToLanes lanes alloc k p

theorem aggregateLaneFlow_def {I' J' K' : Type*} [Fintype K']
    (lanes : K' → Finset (I' × J')) (alloc : K' → I' × J' → ℝ) :
    aggregateLaneFlow lanes alloc = fun p ↦ ∑ k : K', restrictToLanes lanes alloc k p :=
  rfl

@[simp]
theorem aggregateLaneFlow_apply {I' J' K' : Type*} [Fintype K']
    (lanes : K' → Finset (I' × J')) (alloc : K' → I' × J' → ℝ) (p : I' × J') :
    aggregateLaneFlow lanes alloc p = ∑ k : K', restrictToLanes lanes alloc k p :=
  rfl

/-- Total volume `laneAllocationTotal (aggregateLaneFlow lanes alloc)` equals the carrier-lane sum
`∑ k, ∑ p ∈ lanes k, alloc k p`. -/
theorem laneAllocationTotal_aggregateLaneFlow (lanes : K → Finset (I × J))
    (alloc : K → I × J → ℝ) :
    laneAllocationTotal (aggregateLaneFlow lanes alloc) =
      ∑ k : K, ∑ p ∈ lanes k, alloc k p := by
  classical
  rw [laneAllocationTotal_def]
  simp only [aggregateLaneFlow_apply, restrictToLanes_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp

/-- For any feasible allocation `alloc`, its aggregate lane flow totals `A`. -/
theorem IsFeasibleAllocation.laneAllocationTotal_eq {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s q exitCap A alloc) :
    laneAllocationTotal (aggregateLaneFlow lanes alloc) = A := by
  rw [laneAllocationTotal_aggregateLaneFlow]
  exact h.1

/-- Entry-location feasibility implies that under `nextState` driven by
`aggregateLaneFlow lanes alloc`, every entry-location inventory `nextState.entry i` is
nonnegative. -/
theorem IsFeasibleAllocation.nextState_entry_nonneg {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {z : FlowRealization I J} {exitCap : J → ℝ} {A : ℝ}
    {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s z.inflow exitCap A alloc) (i : I) :
    0 ≤ (nextState s (aggregateLaneFlow lanes alloc) z).entry i := by
  simp only [nextState_entry, aggregateLaneFlow_apply]
  rw [Finset.sum_comm]
  have hfrom := h.2.2.1 i
  linarith

/-- Exit-location feasibility implies that under `nextState` driven by
`aggregateLaneFlow lanes alloc` with nonnegative exit outflows `0 ≤ z.outflow j`, every
exit-location inventory `nextState.exit j` stays at or below `exitCap j`. -/
theorem IsFeasibleAllocation.nextState_exit_le_exitCap {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {z : FlowRealization I J} {exitCap : J → ℝ} {A : ℝ}
    {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s z.inflow exitCap A alloc)
    {j : J} (hd : 0 ≤ z.outflow j) :
    (nextState s (aggregateLaneFlow lanes alloc) z).exit j ≤ exitCap j := by
  simp only [nextState_exit, aggregateLaneFlow_apply]
  rw [Finset.sum_comm]
  have hto := h.2.2.2.1 j
  linarith

/-- For any feasible allocation, every covered-lane entry satisfies `alloc k p ≤ x k`. -/
theorem IsFeasibleAllocation.alloc_le_cap {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s q exitCap A alloc) {k : K} {p : I × J}
    (hp : p ∈ lanes k) :
    alloc k p ≤ x k := by
  calc
    alloc k p ≤ ∑ q' ∈ lanes k, alloc k q' :=
      Finset.single_le_sum (fun q' hq' ↦ h.2.2.2.2 k q' hq') hp
    _ ≤ x k := h.2.1 k

/-- Every feasible allocation requires `0 ≤ A`. -/
theorem IsFeasibleAllocation.vol_nonneg {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s q exitCap A alloc) :
    0 ≤ A := by
  rw [← h.1]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun p hp ↦ h.2.2.2.2 k p hp

/-- Every feasible allocation satisfies `A ≤ ∑ k, x k`. -/
theorem IsFeasibleAllocation.vol_le_sum_cap {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ}
    (h : IsFeasibleAllocation lanes x s q exitCap A alloc) :
    A ≤ ∑ k : K, x k := by
  rw [← h.1]
  exact Finset.sum_le_sum fun k _ ↦ h.2.1 k

/-- Canonical lane-supported feasible set of allocations `{alloc | IsFeasibleAllocation ... ∧
IsSupportedOnLanes lanes alloc}` in the finite-dimensional product space `K → I × J → ℝ`. -/
def feasibleAllocSupportSet (lanes : K → Finset (I × J)) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) : Set (K → I × J → ℝ) :=
  {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc ∧ IsSupportedOnLanes lanes alloc}

theorem feasibleAllocSupportSet_def (lanes : K → Finset (I × J)) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    feasibleAllocSupportSet lanes x s q exitCap A =
      {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc ∧
        IsSupportedOnLanes lanes alloc} :=
  rfl

@[simp]
theorem mem_feasibleAllocSupportSet_iff {lanes : K → Finset (I × J)} {x : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ} :
    alloc ∈ feasibleAllocSupportSet lanes x s q exitCap A ↔
      IsFeasibleAllocation lanes x s q exitCap A alloc ∧ IsSupportedOnLanes lanes alloc :=
  Iff.rfl

/-- `feasibleAllocSupportSet` is closed in the product topology on `K → I × J → ℝ`. -/
theorem isClosed_feasibleAllocSupportSet (lanes : K → Finset (I × J)) (x : K → ℝ)
    (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    IsClosed (feasibleAllocSupportSet lanes x s q exitCap A) := by
  have h1 : IsClosed {alloc : K → I × J → ℝ |
      ∑ k : K, ∑ p ∈ lanes k, alloc k p = A} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
      continuous_finset_sum_real (lanes k) _ fun p _ ↦ continuous_eval_alloc k p
  have h2 : IsClosed {alloc : K → I × J → ℝ |
      ∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real (lanes k) _ fun p _ ↦ continuous_eval_alloc k p
  have h3 : IsClosed {alloc : K → I × J → ℝ |
      ∀ i : I, (∑ k : K, ∑ j : J, restrictToLanes lanes alloc k (i, j)) ≤ s.entry i + q i} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
      continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_restrictToLanes_eval lanes k (i, j)
  have h4 : IsClosed {alloc : K → I × J → ℝ |
      ∀ j : J, (∑ k : K, ∑ i : I, restrictToLanes lanes alloc k (i, j)) ≤
        exitCap j - s.exit j} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
      continuous_finset_sum_real Finset.univ _ fun i _ ↦
        continuous_restrictToLanes_eval lanes k (i, j)
  have h5 : IsClosed {alloc : K → I × J → ℝ |
      ∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const (continuous_eval_alloc k p)
  have h6 : IsClosed {alloc : K → I × J → ℝ | IsSupportedOnLanes lanes alloc} := by
    simp only [isSupportedOnLanes_def, Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_eval_alloc k p) continuous_const
  have heq : feasibleAllocSupportSet lanes x s q exitCap A =
      {alloc | ∑ k : K, ∑ p ∈ lanes k, alloc k p = A} ∩
      ({alloc | ∀ k : K, ∑ p ∈ lanes k, alloc k p ≤ x k} ∩
      ({alloc | ∀ i : I,
          (∑ k : K, ∑ j : J, restrictToLanes lanes alloc k (i, j)) ≤ s.entry i + q i} ∩
      ({alloc | ∀ j : J,
          (∑ k : K, ∑ i : I, restrictToLanes lanes alloc k (i, j)) ≤ exitCap j - s.exit j} ∩
      ({alloc | ∀ k : K, ∀ p ∈ lanes k, 0 ≤ alloc k p} ∩
        {alloc | IsSupportedOnLanes lanes alloc})))) := by
    ext alloc
    simp only [feasibleAllocSupportSet_def, isFeasibleAllocation_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- `feasibleAllocSupportSet` is compact in `K → I × J → ℝ` because it is a closed subset of the
compact box `∏ k, ∏ p, [0, max (x k) 0]`. -/
theorem isCompact_feasibleAllocSupportSet (lanes : K → Finset (I × J)) (x : K → ℝ)
    (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    IsCompact (feasibleAllocSupportSet lanes x s q exitCap A) := by
  let box : Set (K → I × J → ℝ) :=
    Set.univ.pi fun k ↦ Set.univ.pi fun _p ↦ Set.Icc 0 (max (x k) 0)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _p ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleAllocSupportSet lanes x s q exitCap A) ?_
  intro alloc ⟨hfeas, hsupp⟩ k _ p _
  by_cases hp : p ∈ lanes k
  · exact ⟨hfeas.2.2.2.2 k p hp, (hfeas.alloc_le_cap hp).trans (le_max_left (x k) 0)⟩
  · rw [hsupp k p hp]
    exact ⟨le_rfl, le_max_right (x k) 0⟩

end FeasibleAllocation

/-! ### 3. Execution cost, compactness attainment, and capacity antitonicity -/

section ExecutionCostOnly

variable {I J K : Type*} [Fintype K]

/-- Total carrier transportation execution cost `∑_{k ∈ K} ∑_{p ∈ lanes k} w k p * alloc k p`. -/
def executionCost (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (alloc : K → I × J → ℝ) : ℝ :=
  ∑ k : K, ∑ p ∈ lanes k, w k p * alloc k p

theorem executionCost_def (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (alloc : K → I × J → ℝ) :
    executionCost lanes w alloc = ∑ k : K, ∑ p ∈ lanes k, w k p * alloc k p :=
  rfl

@[simp]
theorem executionCost_zero (lanes : K → Finset (I × J)) (w : K → I × J → ℝ) :
    executionCost lanes w 0 = 0 := by
  simp [executionCost_def]

@[simp]
theorem executionCost_add (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (alloc₁ alloc₂ : K → I × J → ℝ) :
    executionCost lanes w (alloc₁ + alloc₂) =
      executionCost lanes w alloc₁ + executionCost lanes w alloc₂ := by
  simp only [executionCost_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem executionCost_smul (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (c : ℝ) (alloc : K → I × J → ℝ) :
    executionCost lanes w (c • alloc) = c * executionCost lanes w alloc := by
  simp only [executionCost_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Zeroing out entries outside `lanes k` leaves `executionCost` unchanged. -/
@[simp]
theorem executionCost_restrictToLanes (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (alloc : K → I × J → ℝ) :
    executionCost lanes w (restrictToLanes lanes alloc) = executionCost lanes w alloc := by
  simp only [executionCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  rw [restrictToLanes_apply_of_mem alloc hp]

private lemma continuous_executionCost (lanes : K → Finset (I × J)) (w : K → I × J → ℝ) :
    Continuous (executionCost lanes w) := by
  unfold executionCost
  exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
    continuous_finset_sum_real (lanes k) _ fun p _ ↦
      continuous_const.mul (continuous_eval_alloc k p)

end ExecutionCostOnly

section MinExecutionAndImmediateCost

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The image of `executionCost` over all feasible allocations equals its image over the compact
lane-supported subset `feasibleAllocSupportSet`. -/
theorem image_executionCost_feasible_eq_support (lanes : K → Finset (I × J))
    (w : K → I × J → ℝ) (x : K → ℝ) (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    executionCost lanes w '' {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc} =
      executionCost lanes w '' feasibleAllocSupportSet lanes x s q exitCap A := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_feasibleAllocSupportSet_iff]
  constructor
  · rintro ⟨alloc, hfeas, rfl⟩
    exact ⟨restrictToLanes lanes alloc,
      ⟨(isFeasibleAllocation_restrictToLanes_iff lanes x s q exitCap A alloc).mpr hfeas,
        isSupportedOnLanes_restrictToLanes lanes alloc⟩,
      executionCost_restrictToLanes lanes w alloc⟩
  · rintro ⟨alloc, ⟨hfeas, _⟩, rfl⟩
    exact ⟨alloc, hfeas, rfl⟩

/-- Minimum carrier execution cost `min_{alloc} ∑_k ∑_{p ∈ lanes k} w k p * alloc k p` over all
feasible carrier-lane volume allocations. -/
noncomputable def minExecutionCost (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (x : K → ℝ) (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) : ℝ :=
  sInf (executionCost lanes w '' {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc})

theorem minExecutionCost_def (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (x : K → ℝ) (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    minExecutionCost lanes w x s q exitCap A =
      sInf (executionCost lanes w ''
        {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc}) :=
  rfl

/-- Immediate operational cost `C_t(S_t, A_t, Z_t) = h(S_t) + minExecutionCost` combining total
holding/backorder cost with minimum carrier execution cost. -/
noncomputable def immediateCost (hI : I → ℝ → ℝ) (hJ : J → ℝ → ℝ)
    (lanes : K → Finset (I × J)) (w : K → I × J → ℝ) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) : ℝ :=
  totalHoldingCost hI hJ s + minExecutionCost lanes w x s q exitCap A

theorem immediateCost_def (hI : I → ℝ → ℝ) (hJ : J → ℝ → ℝ)
    (lanes : K → Finset (I × J)) (w : K → I × J → ℝ) (x : K → ℝ) (s : State I J)
    (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    immediateCost hI hJ lanes w x s q exitCap A =
      totalHoldingCost hI hJ s + minExecutionCost lanes w x s q exitCap A :=
  rfl

/-- The set of achievable execution costs over all feasible allocations is always `BddBelow`,
since it coincides with the continuous image of the compact set `feasibleAllocSupportSet`. -/
theorem bddBelow_image_executionCost (lanes : K → Finset (I × J)) (w : K → I × J → ℝ)
    (x : K → ℝ) (s : State I J) (q : I → ℝ) (exitCap : J → ℝ) (A : ℝ) :
    BddBelow (executionCost lanes w ''
      {alloc | IsFeasibleAllocation lanes x s q exitCap A alloc}) := by
  rw [image_executionCost_feasible_eq_support]
  exact ((isCompact_feasibleAllocSupportSet lanes x s q exitCap A).image
    (continuous_executionCost lanes w)).bddBelow

/-- Attainment of `minExecutionCost`: whenever at least one feasible allocation exists, there
exists an optimal lane-supported feasible allocation attaining `minExecutionCost`. -/
theorem minExecutionCost_attained {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc) :
    ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc ∧
      IsSupportedOnLanes lanes alloc ∧
      executionCost lanes w alloc = minExecutionCost lanes w x s q exitCap A := by
  obtain ⟨alloc₀, halloc₀⟩ := hfeas
  have hne : (feasibleAllocSupportSet lanes x s q exitCap A).Nonempty :=
    ⟨restrictToLanes lanes alloc₀,
      (isFeasibleAllocation_restrictToLanes_iff lanes x s q exitCap A alloc₀).mpr halloc₀,
      isSupportedOnLanes_restrictToLanes lanes alloc₀⟩
  obtain ⟨allocStar, ⟨hfStar, hsStar⟩, hmin⟩ :=
    (isCompact_feasibleAllocSupportSet lanes x s q exitCap A).exists_isMinOn hne
      (continuous_executionCost lanes w).continuousOn
  refine ⟨allocStar, hfStar, hsStar, ?_⟩
  rw [minExecutionCost_def, image_executionCost_feasible_eq_support]
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image (executionCost lanes w)) ?_
    rintro _ ⟨alloc, halloc, rfl⟩
    exact hmin halloc
  · exact csInf_le ((isCompact_feasibleAllocSupportSet lanes x s q exitCap A).image
      (continuous_executionCost lanes w)).bddBelow
      ⟨allocStar, ⟨hfStar, hsStar⟩, rfl⟩

/-- Canonical choice of an optimal lane-supported carrier-lane volume allocation attaining
`minExecutionCost` given feasibility. -/
noncomputable def optimalLaneAllocation {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc) : K → I × J → ℝ :=
  (minExecutionCost_attained w hfeas).choose

/-- Specification of `optimalLaneAllocation`: it is feasible, supported on `lanes`, and achieves
`executionCost = minExecutionCost`. -/
theorem optimalLaneAllocation_spec {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc) :
    IsFeasibleAllocation lanes x s q exitCap A (optimalLaneAllocation w hfeas) ∧
      IsSupportedOnLanes lanes (optimalLaneAllocation w hfeas) ∧
      executionCost lanes w (optimalLaneAllocation w hfeas) =
        minExecutionCost lanes w x s q exitCap A :=
  (minExecutionCost_attained w hfeas).choose_spec

/-- Any feasible allocation gives an upper bound on `minExecutionCost`. -/
theorem minExecutionCost_le_of_feasible {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    {alloc : K → I × J → ℝ} (h : IsFeasibleAllocation lanes x s q exitCap A alloc) :
    minExecutionCost lanes w x s q exitCap A ≤ executionCost lanes w alloc :=
  csInf_le (bddBelow_image_executionCost lanes w x s q exitCap A) ⟨alloc, h, rfl⟩

/-- To prove `c ≤ minExecutionCost`, it suffices to exhibit feasibility and show `c` bounds every
feasible allocation's execution cost from below. -/
theorem le_minExecutionCost_of_forall_le {lanes : K → Finset (I × J)} {w : K → I × J → ℝ}
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {c : ℝ}
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc)
    (hle : ∀ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc →
      c ≤ executionCost lanes w alloc) :
    c ≤ minExecutionCost lanes w x s q exitCap A := by
  obtain ⟨alloc₀, halloc₀⟩ := hfeas
  refine le_csInf ⟨executionCost lanes w alloc₀, alloc₀, halloc₀, rfl⟩ ?_
  rintro _ ⟨alloc, halloc, rfl⟩
  exact hle alloc halloc

/-- Nonnegativity of `minExecutionCost` when unit execution rates are nonnegative on covered lanes
and at least one feasible allocation exists. -/
theorem minExecutionCost_nonneg {lanes : K → Finset (I × J)} {w : K → I × J → ℝ}
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hw : ∀ k : K, ∀ p ∈ lanes k, 0 ≤ w k p)
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x s q exitCap A alloc) :
    0 ≤ minExecutionCost lanes w x s q exitCap A := by
  refine le_minExecutionCost_of_forall_le hfeas fun alloc halloc ↦ ?_
  rw [executionCost_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun p hp ↦
    mul_nonneg (hw k p hp) (halloc.2.2.2.2 k p hp)

/-- When aggregate volume is `A = 0` and capacities, entry available stock, and exit remaining
capacities are nonnegative, `0` is the unique lane-supported feasible allocation and
`minExecutionCost = 0` for any cost rates `w`. -/
theorem minExecutionCost_zero_vol {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hentry : ∀ i, 0 ≤ s.entry i + q i)
    (hexit : ∀ j, 0 ≤ exitCap j - s.exit j) :
    minExecutionCost lanes w x s q exitCap 0 = 0 := by
  have hzero : IsFeasibleAllocation lanes x s q exitCap 0 0 := by
    refine ⟨by simp, fun k ↦ by simpa using hx k, ?_, ?_, fun _ _ _ ↦ le_rfl⟩
    · intro i
      have h0 : (∑ k : K, ∑ j : J, restrictToLanes lanes (0 : K → I × J → ℝ) k (i, j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hmem : (i, j) ∈ lanes k <;> simp [hmem]
      rw [h0]
      exact hentry i
    · intro j
      have h0 : (∑ k : K, ∑ i : I, restrictToLanes lanes (0 : K → I × J → ℝ) k (i, j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          by_cases hmem : (i, j) ∈ lanes k <;> simp [hmem]
      rw [h0]
      exact hexit j
  refine le_antisymm ?_ ?_
  · simpa using minExecutionCost_le_of_feasible w hzero
  · refine le_minExecutionCost_of_forall_le ⟨0, hzero⟩ fun alloc halloc ↦ ?_
    have hall0 : ∀ k : K, ∀ p ∈ lanes k, alloc k p = 0 := by
      have hsum0 := halloc.1
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ Finset.sum_nonneg fun p hp ↦ halloc.2.2.2.2 k p hp)] at hsum0
      intro k p hp
      have hk0 := hsum0 k (Finset.mem_univ k)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun q' hq' ↦ halloc.2.2.2.2 k q' hq')] at hk0
      exact hk0 p hp
    rw [executionCost_def]
    refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [hall0 k p hp, mul_zero]

/-- Monotonicity of feasibility with respect to reserved carrier capacities: if `x₁ ≤ x₂`
pointwise, every allocation feasible under `x₁` remains feasible under `x₂`. -/
theorem IsFeasibleAllocation.mono_cap {lanes : K → Finset (I × J)} {x₁ x₂ : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ} {alloc : K → I × J → ℝ}
    (hx : ∀ k, x₁ k ≤ x₂ k) (h : IsFeasibleAllocation lanes x₁ s q exitCap A alloc) :
    IsFeasibleAllocation lanes x₂ s q exitCap A alloc :=
  ⟨h.1, fun k ↦ (h.2.1 k).trans (hx k), h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Antitonicity of `minExecutionCost` in reserved carrier capacities: increasing capacities
`x₁ ≤ x₂` relaxes constraint `\label{eq:imcostccap}` and therefore cannot increase the minimum
execution cost (provided `x₁` admits a feasible allocation). -/
theorem minExecutionCost_antitone_cap {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x₁ x₂ : K → ℝ} {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hx : ∀ k, x₁ k ≤ x₂ k)
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x₁ s q exitCap A alloc) :
    minExecutionCost lanes w x₂ s q exitCap A ≤ minExecutionCost lanes w x₁ s q exitCap A := by
  refine le_minExecutionCost_of_forall_le hfeas fun alloc halloc ↦ ?_
  exact minExecutionCost_le_of_feasible w (halloc.mono_cap hx)

/-- Antitonicity of `immediateCost` in reserved carrier capacities `x₁ ≤ x₂`. -/
theorem immediateCost_antitone_cap (hI : I → ℝ → ℝ) (hJ : J → ℝ → ℝ)
    {lanes : K → Finset (I × J)} (w : K → I × J → ℝ) {x₁ x₂ : K → ℝ}
    {s : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A : ℝ}
    (hx : ∀ k, x₁ k ≤ x₂ k)
    (hfeas : ∃ alloc, IsFeasibleAllocation lanes x₁ s q exitCap A alloc) :
    immediateCost hI hJ lanes w x₂ s q exitCap A ≤
      immediateCost hI hJ lanes w x₁ s q exitCap A := by
  rw [immediateCost_def, immediateCost_def]
  exact add_le_add_right (minExecutionCost_antitone_cap w hx hfeas) _

/-! ### 4. Joint convexity in `(x, s, A)` -/

/-- Convex combinations preserve carrier-lane allocation feasibility jointly in `(x, s, A)`: if
`alloc₁` is feasible for `(x₁, s₁, A₁)` and `alloc₂` is feasible for `(x₂, s₂, A₂)`, then for
`0 ≤ u`, `0 ≤ v`, `u + v = 1`, `u • alloc₁ + v • alloc₂` is feasible for
`(u • x₁ + v • x₂, u • s₁ + v • s₂, u * A₁ + v * A₂)`. -/
theorem IsFeasibleAllocation.convex_comb {lanes : K → Finset (I × J)}
    {x₁ x₂ : K → ℝ} {s₁ s₂ : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A₁ A₂ : ℝ}
    {alloc₁ alloc₂ : K → I × J → ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (h₁ : IsFeasibleAllocation lanes x₁ s₁ q exitCap A₁ alloc₁)
    (h₂ : IsFeasibleAllocation lanes x₂ s₂ q exitCap A₂ alloc₂) :
    IsFeasibleAllocation lanes (u • x₁ + v • x₂) (u • s₁ + v • s₂) q exitCap
      (u * A₁ + v * A₂) (u • alloc₁ + v • alloc₂) := by
  have hlin : ∀ k : K, ∀ p : I × J,
      restrictToLanes lanes (u • alloc₁ + v • alloc₂) k p =
        u * restrictToLanes lanes alloc₁ k p + v * restrictToLanes lanes alloc₂ k p := by
    intro k p
    by_cases hp : p ∈ lanes k
    · simp [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp [hp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁.1, h₂.1]
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 k) hu)
      (mul_le_mul_of_nonneg_left (h₂.2.1 k) hv)
  · intro i
    simp only [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, add_entry, smul_entry]
    have hq : q i = u * q i + v * q i := by linear_combination -(q i) * huv
    have hb₁ := mul_le_mul_of_nonneg_left (h₁.2.2.1 i) hu
    have hb₂ := mul_le_mul_of_nonneg_left (h₂.2.2.1 i) hv
    linarith
  · intro j
    simp only [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, add_exit, smul_exit]
    have hex : exitCap j = u * exitCap j + v * exitCap j := by
      linear_combination -(exitCap j) * huv
    have hb₁ := mul_le_mul_of_nonneg_left (h₁.2.2.2.1 j) hu
    have hb₂ := mul_le_mul_of_nonneg_left (h₂.2.2.2.1 j) hv
    linarith
  · intro k p hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (h₁.2.2.2.2 k p hp)) (mul_nonneg hv (h₂.2.2.2.2 k p hp))

/-- The set of feasible `(x, s, A)` triples admitting at least one carrier-lane volume allocation
is convex in `(K → ℝ) × State I J × ℝ`. -/
theorem convex_feasibleTriple (lanes : K → Finset (I × J)) (q : I → ℝ) (exitCap : J → ℝ) :
    Convex ℝ {t : (K → ℝ) × State I J × ℝ |
      ∃ alloc, IsFeasibleAllocation lanes t.1 t.2.1 q exitCap t.2.2 alloc} := by
  rintro ⟨x₁, s₁, A₁⟩ ⟨alloc₁, h₁⟩ ⟨x₂, s₂, A₂⟩ ⟨alloc₂, h₂⟩ u v hu hv huv
  exact ⟨u • alloc₁ + v • alloc₂, h₁.convex_comb hu hv huv h₂⟩

/-- Joint convexity of `minExecutionCost` in `(x, s, A)`: for feasible triples `(x₁, s₁, A₁)` and
`(x₂, s₂, A₂)` and weights `0 ≤ u`, `0 ≤ v`, `u + v = 1`, the minimum execution cost at the convex
combination is at most the convex combination of the minimum execution costs. -/
theorem minExecutionCost_convex_comb {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x₁ x₂ : K → ℝ} {s₁ s₂ : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A₁ A₂ : ℝ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hfeas₁ : ∃ alloc, IsFeasibleAllocation lanes x₁ s₁ q exitCap A₁ alloc)
    (hfeas₂ : ∃ alloc, IsFeasibleAllocation lanes x₂ s₂ q exitCap A₂ alloc) :
    minExecutionCost lanes w (u • x₁ + v • x₂) (u • s₁ + v • s₂) q exitCap (u * A₁ + v * A₂) ≤
      u * minExecutionCost lanes w x₁ s₁ q exitCap A₁ +
        v * minExecutionCost lanes w x₂ s₂ q exitCap A₂ := by
  obtain ⟨alloc₁, h₁, -, heq₁⟩ := minExecutionCost_attained w hfeas₁
  obtain ⟨alloc₂, h₂, -, heq₂⟩ := minExecutionCost_attained w hfeas₂
  rw [← heq₁, ← heq₂]
  calc
    minExecutionCost lanes w (u • x₁ + v • x₂) (u • s₁ + v • s₂) q exitCap (u * A₁ + v * A₂)
      ≤ executionCost lanes w (u • alloc₁ + v • alloc₂) :=
        minExecutionCost_le_of_feasible w (h₁.convex_comb hu hv huv h₂)
    _ = u * executionCost lanes w alloc₁ + v * executionCost lanes w alloc₂ := by
        rw [executionCost_add, executionCost_smul, executionCost_smul]

/-- Joint convexity of `immediateCost` in `(x, s, A)` whenever all entry holding cost functions
`hI i` and exit holding/backorder cost functions `hJ j` are convex on `ℝ`. -/
theorem immediateCost_convex_comb {hI : I → ℝ → ℝ} {hJ : J → ℝ → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (hI i)) (hhJ : ∀ j, ConvexOn ℝ Set.univ (hJ j))
    {lanes : K → Finset (I × J)} (w : K → I × J → ℝ)
    {x₁ x₂ : K → ℝ} {s₁ s₂ : State I J} {q : I → ℝ} {exitCap : J → ℝ} {A₁ A₂ : ℝ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hfeas₁ : ∃ alloc, IsFeasibleAllocation lanes x₁ s₁ q exitCap A₁ alloc)
    (hfeas₂ : ∃ alloc, IsFeasibleAllocation lanes x₂ s₂ q exitCap A₂ alloc) :
    immediateCost hI hJ lanes w (u • x₁ + v • x₂) (u • s₁ + v • s₂) q exitCap
        (u * A₁ + v * A₂) ≤
      u * immediateCost hI hJ lanes w x₁ s₁ q exitCap A₁ +
        v * immediateCost hI hJ lanes w x₂ s₂ q exitCap A₂ := by
  simp only [immediateCost_def]
  have hhold : totalHoldingCost hI hJ (u • s₁ + v • s₂) ≤
      u * totalHoldingCost hI hJ s₁ + v * totalHoldingCost hI hJ s₂ := by
    simpa only [smul_eq_mul] using
      (convexOn_totalHoldingCost hhI hhJ).2 trivial trivial hu hv huv
  have hexec := minExecutionCost_convex_comb w hu hv huv hfeas₁ hfeas₂
  linarith

end MinExecutionAndImmediateCost

/-! ### 5. Closed-form single-lane two-carrier merit-order formula -/

section SingleLaneMeritOrder

private lemma singleLane_greedy_feasible {lanes : Fin 2 → Finset (Fin 1 × Fin 1)}
    {x : Fin 2 → ℝ} {s : State (Fin 1) (Fin 1)}
    {q : Fin 1 → ℝ} {exitCap : Fin 1 → ℝ} {A : ℝ}
    (hl : ∀ k : Fin 2, lanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hA0 : 0 ≤ A) (hAcap : A ≤ x 0 + x 1)
    (hAentry : A ≤ s.entry 0 + q 0) (hAexit : A ≤ exitCap 0 - s.exit 0) :
    IsFeasibleAllocation lanes x s q exitCap A
      (fun k _ ↦ if k = 0 then min A (x 0) else A - min A (x 0)) := by
  rw [isFeasibleAllocation_iff_ite]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton, Finset.sum_singleton]
    norm_num
  · intro k
    fin_cases k
    · dsimp
      rw [hl 0, Finset.sum_singleton]
      exact min_le_right A (x 0)
    · dsimp
      rw [hl 1, Finset.sum_singleton]
      have hmin : A - x 1 ≤ min A (x 0) := le_min (by linarith) (by linarith)
      linarith
  · intro i
    rw [Subsingleton.elim i 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, hl 0, hl 1, Finset.mem_singleton, ↓reduceIte,
      one_ne_zero]
    linarith
  · intro j
    rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, hl 0, hl 1, Finset.mem_singleton, ↓reduceIte,
      one_ne_zero]
    linarith
  · intro k p _
    fin_cases k
    · simp [le_min hA0 hx0]
    · simp [sub_nonneg.mpr (min_le_left A (x 0))]

private lemma singleLane_swap_feasible {lanes : Fin 2 → Finset (Fin 1 × Fin 1)}
    {x : Fin 2 → ℝ} {s : State (Fin 1) (Fin 1)}
    {q : Fin 1 → ℝ} {exitCap : Fin 1 → ℝ} {A : ℝ}
    (hl : ∀ k : Fin 2, lanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hA0 : 0 ≤ A) (hAcap : A ≤ x 0 + x 1)
    (hAentry : A ≤ s.entry 0 + q 0) (hAexit : A ≤ exitCap 0 - s.exit 0) :
    IsFeasibleAllocation lanes x s q exitCap A
      (fun k _ ↦ if k = 1 then min A (x 1) else A - min A (x 1)) := by
  rw [isFeasibleAllocation_iff_ite]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton, Finset.sum_singleton]
    norm_num
  · intro k
    fin_cases k
    · dsimp
      rw [hl 0, Finset.sum_singleton]
      have hmin : A - x 0 ≤ min A (x 1) := le_min (by linarith) (by linarith)
      linarith
    · dsimp
      rw [hl 1, Finset.sum_singleton]
      exact min_le_right A (x 1)
  · intro i
    rw [Subsingleton.elim i 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, hl 0, hl 1, Finset.mem_singleton, ↓reduceIte,
      zero_ne_one]
    linarith
  · intro j
    rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, hl 0, hl 1, Finset.mem_singleton, ↓reduceIte,
      zero_ne_one]
    linarith
  · intro k p _
    fin_cases k
    · simp [sub_nonneg.mpr (min_le_left A (x 1))]
    · simp [le_min hA0 hx1]

/-- Single-lane two-carrier merit-order formula when carrier `0` is no more expensive than carrier
`1` (`w 0 (0, 0) ≤ w 1 (0, 0)`): the minimum execution cost dispatches up to `min A (x 0)` units
to carrier `0` and the residual `A - min A (x 0)` units to carrier `1`. -/
theorem minExecutionCost_singleLane_twoCarriers_le
    {lanes : Fin 2 → Finset (Fin 1 × Fin 1)} {w : Fin 2 → Fin 1 × Fin 1 → ℝ}
    {x : Fin 2 → ℝ} {s : State (Fin 1) (Fin 1)} {q : Fin 1 → ℝ} {exitCap : Fin 1 → ℝ} {A : ℝ}
    (hl : ∀ k : Fin 2, lanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hA0 : 0 ≤ A) (hAcap : A ≤ x 0 + x 1)
    (hAentry : A ≤ s.entry 0 + q 0) (hAexit : A ≤ exitCap 0 - s.exit 0)
    (hw : w 0 (0, 0) ≤ w 1 (0, 0)) :
    minExecutionCost lanes w x s q exitCap A =
      w 0 (0, 0) * min A (x 0) + w 1 (0, 0) * (A - min A (x 0)) := by
  let g : Fin 2 → Fin 1 × Fin 1 → ℝ :=
    fun k _ ↦ if k = 0 then min A (x 0) else A - min A (x 0)
  have hg : IsFeasibleAllocation lanes x s q exitCap A g :=
    singleLane_greedy_feasible hl hx0 hx1 hA0 hAcap hAentry hAexit
  have hg_cost : executionCost lanes w g =
      w 0 (0, 0) * min A (x 0) + w 1 (0, 0) * (A - min A (x 0)) := by
    rw [executionCost_def, Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton,
      Finset.sum_singleton]
    simp [g]
  refine le_antisymm ?_ ?_
  · rw [← hg_cost]
    exact minExecutionCost_le_of_feasible w hg
  · refine le_minExecutionCost_of_forall_le ⟨g, hg⟩ fun alloc halloc ↦ ?_
    have hvol := halloc.1
    rw [Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton, Finset.sum_singleton] at hvol
    have hcap0 := halloc.2.1 0
    rw [hl 0, Finset.sum_singleton] at hcap0
    have hnn1 : 0 ≤ alloc 1 (0, 0) :=
      halloc.2.2.2.2 1 (0, 0) (by rw [hl 1]; exact Finset.mem_singleton_self _)
    have ha0_le : alloc 0 (0, 0) ≤ min A (x 0) := le_min (by linarith) hcap0
    have hcost : executionCost lanes w alloc =
        w 0 (0, 0) * alloc 0 (0, 0) + w 1 (0, 0) * alloc 1 (0, 0) := by
      rw [executionCost_def, Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton,
        Finset.sum_singleton]
    rw [hcost]
    have hdiff : 0 ≤ (w 1 (0, 0) - w 0 (0, 0)) * (min A (x 0) - alloc 0 (0, 0)) :=
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ha0_le)
    have ha1_eq : alloc 1 (0, 0) = A - alloc 0 (0, 0) := by linarith
    rw [ha1_eq]
    linarith

/-- Single-lane two-carrier merit-order formula when carrier `1` is no more expensive than carrier
`0` (`w 1 (0, 0) ≤ w 0 (0, 0)`): the minimum execution cost dispatches up to `min A (x 1)` units
to carrier `1` and the residual `A - min A (x 1)` units to carrier `0`. -/
theorem minExecutionCost_singleLane_twoCarriers_ge
    {lanes : Fin 2 → Finset (Fin 1 × Fin 1)} {w : Fin 2 → Fin 1 × Fin 1 → ℝ}
    {x : Fin 2 → ℝ} {s : State (Fin 1) (Fin 1)} {q : Fin 1 → ℝ} {exitCap : Fin 1 → ℝ} {A : ℝ}
    (hl : ∀ k : Fin 2, lanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hA0 : 0 ≤ A) (hAcap : A ≤ x 0 + x 1)
    (hAentry : A ≤ s.entry 0 + q 0) (hAexit : A ≤ exitCap 0 - s.exit 0)
    (hw : w 1 (0, 0) ≤ w 0 (0, 0)) :
    minExecutionCost lanes w x s q exitCap A =
      w 1 (0, 0) * min A (x 1) + w 0 (0, 0) * (A - min A (x 1)) := by
  let g : Fin 2 → Fin 1 × Fin 1 → ℝ :=
    fun k _ ↦ if k = 1 then min A (x 1) else A - min A (x 1)
  have hg : IsFeasibleAllocation lanes x s q exitCap A g :=
    singleLane_swap_feasible hl hx0 hx1 hA0 hAcap hAentry hAexit
  have hg_cost : executionCost lanes w g =
      w 1 (0, 0) * min A (x 1) + w 0 (0, 0) * (A - min A (x 1)) := by
    rw [executionCost_def, Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton,
      Finset.sum_singleton]
    simp only [g, Fin.isValue, zero_ne_one, ↓reduceIte]
    ring
  refine le_antisymm ?_ ?_
  · rw [← hg_cost]
    exact minExecutionCost_le_of_feasible w hg
  · refine le_minExecutionCost_of_forall_le ⟨g, hg⟩ fun alloc halloc ↦ ?_
    have hvol := halloc.1
    rw [Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton, Finset.sum_singleton] at hvol
    have hcap1 := halloc.2.1 1
    rw [hl 1, Finset.sum_singleton] at hcap1
    have hnn0 : 0 ≤ alloc 0 (0, 0) :=
      halloc.2.2.2.2 0 (0, 0) (by rw [hl 0]; exact Finset.mem_singleton_self _)
    have ha1_le : alloc 1 (0, 0) ≤ min A (x 1) := le_min (by linarith) hcap1
    have hcost : executionCost lanes w alloc =
        w 0 (0, 0) * alloc 0 (0, 0) + w 1 (0, 0) * alloc 1 (0, 0) := by
      rw [executionCost_def, Fin.sum_univ_two, hl 0, hl 1, Finset.sum_singleton,
        Finset.sum_singleton]
    rw [hcost]
    have hdiff : 0 ≤ (w 0 (0, 0) - w 1 (0, 0)) * (min A (x 1) - alloc 1 (0, 0)) :=
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ha1_le)
    have ha0_eq : alloc 0 (0, 0) = A - alloc 1 (0, 0) := by linarith
    rw [ha0_eq]
    linarith

/-- Unified closed-form single-lane two-carrier merit-order formula for `minExecutionCost`,
branching on `w 0 (0, 0) ≤ w 1 (0, 0)`. -/
theorem minExecutionCost_singleLane_twoCarriers
    {lanes : Fin 2 → Finset (Fin 1 × Fin 1)} {w : Fin 2 → Fin 1 × Fin 1 → ℝ}
    {x : Fin 2 → ℝ} {s : State (Fin 1) (Fin 1)} {q : Fin 1 → ℝ} {exitCap : Fin 1 → ℝ} {A : ℝ}
    (hl : ∀ k : Fin 2, lanes k = ({(0, 0)} : Finset (Fin 1 × Fin 1)))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hA0 : 0 ≤ A) (hAcap : A ≤ x 0 + x 1)
    (hAentry : A ≤ s.entry 0 + q 0) (hAexit : A ≤ exitCap 0 - s.exit 0) :
    minExecutionCost lanes w x s q exitCap A =
      if w 0 (0, 0) ≤ w 1 (0, 0) then
        w 0 (0, 0) * min A (x 0) + w 1 (0, 0) * (A - min A (x 0))
      else
        w 1 (0, 0) * min A (x 1) + w 0 (0, 0) * (A - min A (x 1)) := by
  split_ifs with hw
  · exact minExecutionCost_singleLane_twoCarriers_le hl hx0 hx1 hA0 hAcap hAentry hAexit hw
  · exact minExecutionCost_singleLane_twoCarriers_ge hl hx0 hx1 hA0 hAcap hAentry hAexit
      (le_of_not_ge hw)

end SingleLaneMeritOrder

/-! ### 6. Concrete multi-lane `Fin 2` witness -/

section ConcreteMultiLaneWitness

/-- Concrete 2-carrier, 2-entry, 1-exit lane coverage where carrier `0` covers only lane `(0, 0)`
and carrier `1` (spot) covers both `(0, 0)` and `(1, 0)`. -/
def sampleTwoLanes : Fin 2 → Finset (Fin 2 × Fin 1)
  | 0 => {(0, 0)}
  | 1 => Finset.univ

/-- Concrete allocation on `sampleTwoLanes` shipping `3` units on `(0, 0)` via carrier `0`, `1`
unit on `(0, 0)` via carrier `1`, and `2` units on `(1, 0)` via carrier `1` (total `A = 6`). -/
def sampleTwoLaneAlloc : Fin 2 → Fin 2 × Fin 1 → ℝ
  | 0, (0, 0) => 3
  | 0, (1, 0) => 0
  | 1, (0, 0) => 1
  | 1, (1, 0) => 2

/-- `sampleTwoLaneAlloc` satisfies `IsFeasibleAllocation` and `IsSupportedOnLanes` on a genuine
2-entry, 1-exit, 2-carrier system with partial strategic lane coverage. -/
theorem isFeasibleAllocation_sampleTwoLane :
    IsFeasibleAllocation sampleTwoLanes
      (fun k ↦ if k = 0 then 3 else 5)
      ⟨fun i ↦ if i = 0 then 2 else 1, fun _ ↦ 2⟩
      (fun i ↦ if i = 0 then 2 else 2)
      (fun _ ↦ 8)
      6
      sampleTwoLaneAlloc ∧
    IsSupportedOnLanes sampleTwoLanes sampleTwoLaneAlloc := by
  constructor
  · rw [isFeasibleAllocation_iff_ite]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      have h0 : sampleTwoLanes 0 = {(0, 0)} := rfl
      have h1 : sampleTwoLanes 1 = Finset.univ := rfl
      rw [h0, h1, Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fintype.sum_unique, Fintype.sum_unique]
      simp only [Fin.default_eq_zero, sampleTwoLaneAlloc]
      norm_num
    · intro k
      fin_cases k
      · dsimp
        change ∑ p ∈ ({(0, 0)} : Finset (Fin 2 × Fin 1)), sampleTwoLaneAlloc 0 p ≤ _
        rw [Finset.sum_singleton]
        simp [sampleTwoLaneAlloc]
      · dsimp
        change ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 1)), sampleTwoLaneAlloc 1 p ≤ _
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        simp only [Fin.default_eq_zero, Fin.isValue, sampleTwoLaneAlloc]
        norm_num
    · intro i
      fin_cases i
      · dsimp
        rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        simp only [Fin.default_eq_zero, Fin.isValue, sampleTwoLanes, Finset.mem_singleton,
          ↓reduceIte, Finset.mem_univ, sampleTwoLaneAlloc]
        norm_num
      · dsimp
        rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        simp only [Fin.default_eq_zero, Fin.isValue, sampleTwoLanes, Finset.mem_singleton,
          Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, Finset.mem_univ, sampleTwoLaneAlloc]
        norm_num
    · intro j
      rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, sampleTwoLanes, Finset.mem_singleton, Prod.mk.injEq, one_ne_zero,
        false_and, ↓reduceIte, Finset.mem_univ, sampleTwoLaneAlloc]
      norm_num
    · intro k p _
      rcases p with ⟨i, j⟩
      rw [Subsingleton.elim j 0]
      fin_cases k <;> fin_cases i <;>
        dsimp [sampleTwoLaneAlloc] <;> norm_num
  · intro k p hp
    rcases p with ⟨i, j⟩
    fin_cases k <;> fin_cases i <;> fin_cases j
    · exact absurd (Finset.mem_singleton_self _) hp
    · rfl
    · exact absurd (Finset.mem_univ _) hp
    · exact absurd (Finset.mem_univ _) hp

/-- Negative benchmark check: the zero allocation is not feasible on the `sampleTwoLanes` instance
with positive aggregate demand `A = 6`. -/
theorem sampleTwoLane_zero_infeasible :
    ¬ IsFeasibleAllocation sampleTwoLanes
      (fun k ↦ if k = 0 then 3 else 5)
      ⟨fun i ↦ if i = 0 then 2 else 1, fun _ ↦ 2⟩
      (fun i ↦ if i = 0 then 2 else 2)
      (fun _ ↦ 8)
      6
      0 := by
  intro h
  have hvol := h.1
  simp at hvol

/-- Exact evaluation `minExecutionCost = 42` on the 2-entry, 1-exit, 2-carrier witness when
carrier `0` charges `4` on `(0, 0)` and carrier `1` charges `10` on both `(0, 0)` and `(1, 0)`:
carrier `0` is saturated at capacity `3` and carrier `1` carries the remaining `3` units. -/
theorem minExecutionCost_sampleTwoLane :
    minExecutionCost sampleTwoLanes
      (fun k _ ↦ if k = 0 then 4 else 10)
      (fun k ↦ if k = 0 then 3 else 5)
      ⟨fun i ↦ if i = 0 then 2 else 1, fun _ ↦ 2⟩
      (fun i ↦ if i = 0 then 2 else 2)
      (fun _ ↦ 8)
      6 = 42 := by
  let w : Fin 2 → Fin 2 × Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 else 10
  have hfeas := isFeasibleAllocation_sampleTwoLane.1
  have hcost_sample : executionCost sampleTwoLanes w sampleTwoLaneAlloc = 42 := by
    rw [executionCost_def, Fin.sum_univ_two]
    have h0 : sampleTwoLanes 0 = {(0, 0)} := rfl
    have h1 : sampleTwoLanes 1 = Finset.univ := rfl
    rw [h0, h1, Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, w, ↓reduceIte, one_ne_zero, sampleTwoLaneAlloc]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [← hcost_sample]
    exact minExecutionCost_le_of_feasible w hfeas
  · refine le_minExecutionCost_of_forall_le ⟨sampleTwoLaneAlloc, hfeas⟩ fun alloc halloc ↦ ?_
    have hvol := halloc.1
    have hcap0 := halloc.2.1 0
    have h0 : sampleTwoLanes 0 = {(0, 0)} := rfl
    have h1 : sampleTwoLanes 1 = Finset.univ := rfl
    rw [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_unique, Fintype.sum_unique] at hvol
    simp only [Fin.default_eq_zero] at hvol
    rw [h0, Finset.sum_singleton] at hcap0
    simp only [Fin.isValue, ↓reduceIte] at hcap0
    rw [executionCost_def, Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fin.default_eq_zero, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith

end ConcreteMultiLaneWitness

end Papers.arxiv_2505_01808.DrayageProcurement

end
