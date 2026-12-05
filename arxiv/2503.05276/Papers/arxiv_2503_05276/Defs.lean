module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umur Hasturk, Albert H. Schrotenboer, Kees
   Jan Roodbergen, Evrim Ursavas, "Constrained Reinforcement Learning for the Dynamic Inventory
   Routing Problem under Stochastic Supply and Demand", arXiv:2503.05276,
   https://arxiv.org/abs/2503.05276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Inventory Routing Problem: Core MDP Definitions and Transitions

This module formalizes the Markov decision process (MDP) primitives, mixed-integer action region,
single-period transition operators, cost decomposition, shared algorithmic state records, and
concrete benchmark instances for the Dynamic Inventory Routing Problem (DIRP) under stochastic
supply and demand (`arXiv:2503.05276`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_05276.DIRPInstance`, `Papers.arxiv_2503_05276.IsWellPosedDIRP`:
  problem parameters `(U, C, q, W, w, d, ρ, h_s, h_c, ℓ)` and parameter well-posedness predicate.
* `Papers.arxiv_2503_05276.stateSpace`, `Papers.arxiv_2503_05276.discreteStateSpace`,
  `Papers.arxiv_2503_05276.card_discreteStateSpace`: continuous box state space `∏ᵢ [0, Uᵢ]`
  (nonempty, convex, compact) and discrete grid cardinality `∏ᵢ (Uᵢ + 1)`.
* `Papers.arxiv_2503_05276.IsFeasibleActionPair`,
  `Papers.arxiv_2503_05276.feasibleActionPairs`,
  `Papers.arxiv_2503_05276.feasibleActionSet`,
  `Papers.arxiv_2503_05276.exists_int_vehicles_iff`: mixed-integer feasible action region,
  integer-vehicle equivalence, compactness, and minimum attainment
  `exists_isLeast_on_feasibleActionPairs`.
* `Papers.arxiv_2503_05276.minVehicles`,
  `Papers.arxiv_2503_05276.mem_feasibleActionSet_iff_minVehicles`,
  `Papers.arxiv_2503_05276.actionCost_minVehicles_le`: minimal vehicle dispatch `⌈aᵢ / C⌉₊`
  eliminating integer variables and minimizing transportation cost for fixed `a`.
* `Papers.arxiv_2503_05276.posPart`, `Papers.arxiv_2503_05276.negPart`,
  `Papers.arxiv_2503_05276.actionCost`, `Papers.arxiv_2503_05276.postDecisionState`,
  `Papers.arxiv_2503_05276.stochCost`, `Papers.arxiv_2503_05276.nextPreDecisionState`:
  costs, transitions, state-space invariance, and inventory / overflow / lost-sales balances.
* `Papers.arxiv_2503_05276.CRLLearnerState`, `Papers.arxiv_2503_05276.LCRLPlan`,
  `Papers.arxiv_2503_05276.SSPair`, `Papers.arxiv_2503_05276.SSCandidate`,
  `Papers.arxiv_2503_05276.SSSearchState`: shared pure-value record structures for CRL, LCRL,
  and the `(s, S)`-policy heuristic.
* `Papers.arxiv_2503_05276.toyStageInstance`, `Papers.arxiv_2503_05276.viBenchmarkInstance`,
  `Papers.arxiv_2503_05276.largeBenchmarkInstance`: verified one-period trace and benchmark
  instances.

## Source correspondence

* Section 3 (`\label{probdef}`, lines 276–309) — `DIRPInstance`, `IsWellPosedDIRP`, `stateSpace`,
  `unitVehicleCost`, `transportCost`, `actionCost`, `postDecisionState`, `supplierStochCost`,
  `custStochCost`, `stochCost`, `nextPreDecisionState`.
* Constraints `\label{totAction}`–`\label{MDP-end}` (lines 282–289) — `IsFeasibleActionPair`,
  `exists_int_vehicles_iff`, `feasibleActionPairs`, `feasibleActionSet`, `minVehicles`,
  `mem_feasibleActionSet_iff_minVehicles`.
* Section 3, Figures 1–2 (`\label{fig:timeline}`, lines 309–385) —
  `toyStageInstance`, `toyPreState`, `toyAction`, `toyVehicles`, `toyRealization`, and verified
  single-period state and cost theorems.
* Section 4 (`\label{CRL}`, line 451 & Algorithm 1 `\label{RLalgo}`, lines 477–499) —
  `discreteStateSpace`, `card_discreteStateSpace`, `CRLLearnerState`, `initCRLLearnerState`.
* Section 4.1 (`\label{sect:LCRL}`, `\label{LMIP-start}`–`\label{LMIP-end}`, lines 518–546) —
  `LCRLPlan`.
* Section 5.1 (`\label{sect:SS}`, `\label{SSMIPStart}`–`\label{SSMIPEnd}`, Algorithm 2
  `\label{SSalgo}`, lines 564–608) — `SSPair`, `SSCandidate`, `SSSearchState`.
* Section 6.1 (lines 688–690), Section 6.3, and Appendix B
  (`\label{sec:instGen}`, line 1314) — `viBenchmarkInstance`, `largeBenchmarkInstance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05276

/-! ### 1. Core DIRP Instance and Well-Posedness -/

/-- Problem parameters of a single-supplier, `N`-customer Dynamic Inventory Routing Problem (DIRP),
where `0 : Fin (N + 1)` is the supplier and `i.succ : Fin (N + 1)` (`i : Fin N`) is customer `i`. -/
@[ext] structure DIRPInstance (N : ℕ) where
  /-- Storage capacity `U_i` at each location `i` (`0` for supplier, `i.succ` for customer `i`). -/
  cap : Fin (N + 1) → ℝ
  /-- Homogeneous per-vehicle transport capacity `C`. -/
  vehicleCap : ℝ
  /-- Total number of available vehicles `q` in the homogeneous fleet. -/
  fleetSize : ℕ
  /-- Fixed dispatch cost `W` per vehicle trip. -/
  fixedVehicleCost : ℝ
  /-- Variable transportation cost `w` per unit of round-trip distance. -/
  distCostRate : ℝ
  /-- One-way distance `d_i` between the supplier and customer `i`. -/
  dist : Fin N → ℝ
  /-- Unit revenue `ρ` earned per item sold externally from the supplier. -/
  salePrice : ℝ
  /-- Per-unit end-of-period inventory holding cost `h_s` at the supplier. -/
  supplierHoldCost : ℝ
  /-- Per-unit end-of-period inventory holding cost `h_c` at customer locations. -/
  custHoldCost : ℝ
  /-- Per-unit penalty `ℓ` for unsatisfied demand (lost sales) at customer locations. -/
  lostSalePenalty : ℝ

section Parametric

variable {N : ℕ}

/-- Physical and economic well-posedness of a `DIRPInstance`: non-negative capacities, strictly
positive vehicle capacity, non-negative distances, and non-negative unit cost/revenue rates. -/
def IsWellPosedDIRP (inst : DIRPInstance N) : Prop :=
  (∀ i, 0 ≤ inst.cap i) ∧ 0 < inst.vehicleCap ∧ 0 ≤ inst.fixedVehicleCost ∧
    0 ≤ inst.distCostRate ∧ (∀ i, 0 ≤ inst.dist i) ∧ 0 ≤ inst.salePrice ∧
    0 ≤ inst.supplierHoldCost ∧ 0 ≤ inst.custHoldCost ∧ 0 ≤ inst.lostSalePenalty

lemma isWellPosedDIRP_def (inst : DIRPInstance N) :
    IsWellPosedDIRP inst = ((∀ i, 0 ≤ inst.cap i) ∧ 0 < inst.vehicleCap ∧
      0 ≤ inst.fixedVehicleCost ∧ 0 ≤ inst.distCostRate ∧ (∀ i, 0 ≤ inst.dist i) ∧
      0 ≤ inst.salePrice ∧ 0 ≤ inst.supplierHoldCost ∧ 0 ≤ inst.custHoldCost ∧
      0 ≤ inst.lostSalePenalty) := rfl
@[simp, grind =] lemma isWellPosedDIRP_iff {inst : DIRPInstance N} :
    IsWellPosedDIRP inst ↔ (∀ i, 0 ≤ inst.cap i) ∧ 0 < inst.vehicleCap ∧
      0 ≤ inst.fixedVehicleCost ∧ 0 ≤ inst.distCostRate ∧ (∀ i, 0 ≤ inst.dist i) ∧
      0 ≤ inst.salePrice ∧ 0 ≤ inst.supplierHoldCost ∧ 0 ≤ inst.custHoldCost ∧
      0 ≤ inst.lostSalePenalty := Iff.rfl
lemma IsWellPosedDIRP.cap_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst)
    (i : Fin (N + 1)) : 0 ≤ inst.cap i := h.1 i
lemma IsWellPosedDIRP.vehicleCap_pos {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 < inst.vehicleCap := h.2.1
lemma IsWellPosedDIRP.vehicleCap_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.vehicleCap := h.vehicleCap_pos.le
lemma IsWellPosedDIRP.vehicleCap_ne_zero {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    inst.vehicleCap ≠ 0 := h.vehicleCap_pos.ne'
lemma IsWellPosedDIRP.fixedVehicleCost_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.fixedVehicleCost := h.2.2.1
lemma IsWellPosedDIRP.distCostRate_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.distCostRate := h.2.2.2.1
lemma IsWellPosedDIRP.dist_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) (i : Fin N) :
    0 ≤ inst.dist i := h.2.2.2.2.1 i
lemma IsWellPosedDIRP.salePrice_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.salePrice := h.2.2.2.2.2.1
lemma IsWellPosedDIRP.supplierHoldCost_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.supplierHoldCost := h.2.2.2.2.2.2.1
lemma IsWellPosedDIRP.custHoldCost_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.custHoldCost := h.2.2.2.2.2.2.2.1
lemma IsWellPosedDIRP.lostSalePenalty_nonneg {inst : DIRPInstance N} (h : IsWellPosedDIRP inst) :
    0 ≤ inst.lostSalePenalty := h.2.2.2.2.2.2.2.2

/-! ### 2. Continuous State Space and Discrete State-Space Cardinality -/

/-- Continuous inventory state space `∏ᵢ [0, Uᵢ]` of a DIRP instance. -/
def stateSpace (inst : DIRPInstance N) : Set (Fin (N + 1) → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Icc 0 (inst.cap i))

lemma stateSpace_def (inst : DIRPInstance N) :
    stateSpace inst = Set.pi Set.univ (fun i ↦ Set.Icc 0 (inst.cap i)) := rfl
@[simp, grind =] lemma mem_stateSpace_iff {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ} :
    x ∈ stateSpace inst ↔ ∀ i, 0 ≤ x i ∧ x i ≤ inst.cap i := by
  simp only [stateSpace, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
lemma nonneg_of_mem_stateSpace {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) (i : Fin (N + 1)) : 0 ≤ x i := (mem_stateSpace_iff.mp hx i).1
lemma le_cap_of_mem_stateSpace {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) (i : Fin (N + 1)) : x i ≤ inst.cap i :=
  (mem_stateSpace_iff.mp hx i).2
lemma zero_mem_stateSpace {inst : DIRPInstance N} (hcap : ∀ i, 0 ≤ inst.cap i) :
    (0 : Fin (N + 1) → ℝ) ∈ stateSpace inst := mem_stateSpace_iff.mpr fun i ↦ ⟨le_rfl, hcap i⟩
lemma cap_mem_stateSpace {inst : DIRPInstance N} (hcap : ∀ i, 0 ≤ inst.cap i) :
    inst.cap ∈ stateSpace inst := mem_stateSpace_iff.mpr fun i ↦ ⟨hcap i, le_rfl⟩

/-- The continuous state space `stateSpace inst` is nonempty when capacities are non-negative. -/
theorem stateSpace_nonempty {inst : DIRPInstance N} (hcap : ∀ i, 0 ≤ inst.cap i) :
    (stateSpace inst).Nonempty := ⟨0, zero_mem_stateSpace hcap⟩
lemma IsWellPosedDIRP.stateSpace_nonempty {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) :
    (stateSpace inst).Nonempty := Papers.arxiv_2503_05276.stateSpace_nonempty hw.cap_nonneg

/-- The continuous inventory state space `stateSpace inst` is convex over `ℝ`. -/
theorem convex_stateSpace (inst : DIRPInstance N) : Convex ℝ (stateSpace inst) :=
  convex_pi fun i _ ↦ convex_Icc 0 (inst.cap i)
/-- The continuous inventory state space `stateSpace inst` is closed. -/
theorem isClosed_stateSpace (inst : DIRPInstance N) : IsClosed (stateSpace inst) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc
/-- The continuous inventory state space `stateSpace inst` is compact. -/
theorem isCompact_stateSpace (inst : DIRPInstance N) : IsCompact (stateSpace inst) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- Finite integer inventory grid `∏ᵢ {0, …, Uᵢ}` under discrete replenishment and realizations. -/
def discreteStateSpace (U : Fin (N + 1) → ℕ) : Finset (Fin (N + 1) → ℕ) :=
  Fintype.piFinset (fun i ↦ Finset.Iic (U i))
lemma discreteStateSpace_def (U : Fin (N + 1) → ℕ) :
    discreteStateSpace U = Fintype.piFinset (fun i ↦ Finset.Iic (U i)) := rfl
@[simp, grind =] lemma mem_discreteStateSpace_iff {U x : Fin (N + 1) → ℕ} :
    x ∈ discreteStateSpace U ↔ ∀ i, x i ≤ U i := by simp [discreteStateSpace]
lemma zero_mem_discreteStateSpace (U : Fin (N + 1) → ℕ) :
    (0 : Fin (N + 1) → ℕ) ∈ discreteStateSpace U := by simp
lemma discreteStateSpace_nonempty (U : Fin (N + 1) → ℕ) : (discreteStateSpace U).Nonempty :=
  ⟨0, zero_mem_discreteStateSpace U⟩

/-- Exact cardinality of the discrete state grid: `|∏ᵢ {0, …, Uᵢ}| = ∏ᵢ (Uᵢ + 1)`. -/
theorem card_discreteStateSpace (U : Fin (N + 1) → ℕ) :
    (discreteStateSpace U).card = ∏ i : Fin (N + 1), (U i + 1) := by
  simp [discreteStateSpace, Fintype.card_piFinset, Nat.card_Iic]

lemma cast_mem_stateSpace_of_mem_discreteStateSpace {inst : DIRPInstance N}
    {U x : Fin (N + 1) → ℕ} (hU : ∀ i, (U i : ℝ) ≤ inst.cap i) (hx : x ∈ discreteStateSpace U) :
    (fun i ↦ (x i : ℝ)) ∈ stateSpace inst :=
  mem_stateSpace_iff.mpr fun i ↦
    ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (mem_discreteStateSpace_iff.mp hx i)).trans (hU i)⟩

/-! ### 3. Mixed-Integer Feasible Action Region and Minimal Vehicle Dispatch -/

/-- Feasibility of continuous allocation `a : Fin (N + 1) → ℝ` paired with integer vehicle
dispatches `b : Fin N → ℕ` from pre-decision state `x`. -/
def IsFeasibleActionPair (inst : DIRPInstance N) (x a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) : Prop :=
  (∑ i : Fin (N + 1), a i ≤ x 0) ∧ (∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ) ∧
    (∀ i : Fin N, a i.succ ≤ inst.vehicleCap * (b i : ℝ)) ∧
    (∑ i : Fin N, b i ≤ inst.fleetSize) ∧ (∀ i : Fin (N + 1), 0 ≤ a i)

lemma isFeasibleActionPair_def (inst : DIRPInstance N) (x a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) :
    IsFeasibleActionPair inst x a b = ((∑ i : Fin (N + 1), a i ≤ x 0) ∧
      (∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ) ∧
      (∀ i : Fin N, a i.succ ≤ inst.vehicleCap * (b i : ℝ)) ∧
      (∑ i : Fin N, b i ≤ inst.fleetSize) ∧ (∀ i : Fin (N + 1), 0 ≤ a i)) := rfl
@[simp, grind =] lemma isFeasibleActionPair_iff {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} : IsFeasibleActionPair inst x a b ↔ (∑ i : Fin (N + 1), a i ≤ x 0) ∧
      (∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ) ∧
      (∀ i : Fin N, a i.succ ≤ inst.vehicleCap * (b i : ℝ)) ∧
      (∑ i : Fin N, b i ≤ inst.fleetSize) ∧ (∀ i : Fin (N + 1), 0 ≤ a i) := Iff.rfl
lemma IsFeasibleActionPair.sum_le_supplier {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) : ∑ i : Fin (N + 1), a i ≤ x 0 := h.1
lemma IsFeasibleActionPair.cust_le_cap {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) (i : Fin N) :
    x i.succ + a i.succ ≤ inst.cap i.succ := h.2.1 i
lemma IsFeasibleActionPair.le_vehicleCap_mul {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) (i : Fin N) :
    a i.succ ≤ inst.vehicleCap * (b i : ℝ) := h.2.2.1 i
lemma IsFeasibleActionPair.sum_vehicles_le {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) : ∑ i : Fin N, b i ≤ inst.fleetSize :=
  h.2.2.2.1
lemma IsFeasibleActionPair.action_nonneg {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) (i : Fin (N + 1)) : 0 ≤ a i :=
  h.2.2.2.2 i
lemma IsFeasibleActionPair.action_le_supplier {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ}
    {b : Fin N → ℕ} (h : IsFeasibleActionPair inst x a b) (j : Fin (N + 1)) : a j ≤ x 0 :=
  (Finset.single_le_sum (fun i _ ↦ h.action_nonneg i) (Finset.mem_univ j)).trans h.sum_le_supplier

/-- Equivalence between `ℕ`-valued vehicle counts in `IsFeasibleActionPair` and `ℤ`-valued vehicle
variables satisfying `0 ≤ bz i` for each customer `i`. -/
theorem exists_int_vehicles_iff (inst : DIRPInstance N) (x a : Fin (N + 1) → ℝ) :
    (∃ b : Fin N → ℕ, IsFeasibleActionPair inst x a b) ↔
      ∃ bz : Fin N → ℤ, (∀ i : Fin N, 0 ≤ bz i) ∧ (∑ i : Fin (N + 1), a i ≤ x 0) ∧
        (∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ) ∧
        (∀ i : Fin N, a i.succ ≤ inst.vehicleCap * (bz i : ℝ)) ∧
        (∑ i : Fin N, bz i ≤ (inst.fleetSize : ℤ)) ∧ (∀ i : Fin (N + 1), 0 ≤ a i) := by
  constructor
  · rintro ⟨b, hsum, hcust, htruck, hfleet, hnonneg⟩
    refine ⟨fun i ↦ (b i : ℤ), fun i ↦ Nat.cast_nonneg (b i), hsum, hcust,
      fun i ↦ by simpa using htruck i, ?_, hnonneg⟩
    rw [← Nat.cast_sum Finset.univ b]; exact Int.ofNat_le.mpr hfleet
  · rintro ⟨bz, hbz, hsum, hcust, htruck, hfleet, hnonneg⟩
    choose b hb using fun i ↦ Int.eq_ofNat_of_zero_le (hbz i)
    refine ⟨b, hsum, hcust, fun i ↦ ?_, ?_, hnonneg⟩
    · have hcast : (bz i : ℝ) = (b i : ℝ) := by exact_mod_cast hb i
      simpa [hcast] using htruck i
    · have hsum_eq : (∑ i : Fin N, bz i) = ((∑ i : Fin N, b i : ℕ) : ℤ) := by
        simp [hb, Nat.cast_sum]
      rw [hsum_eq] at hfleet; exact Int.ofNat_le.mp hfleet

/-- Set of feasible mixed-integer action pairs `(a, b)` available at pre-decision state `x`. -/
def feasibleActionPairs (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) :
    Set ((Fin (N + 1) → ℝ) × (Fin N → ℕ)) := {ab | IsFeasibleActionPair inst x ab.1 ab.2}

lemma feasibleActionPairs_def (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) :
    feasibleActionPairs inst x = {ab | IsFeasibleActionPair inst x ab.1 ab.2} := rfl
@[simp, grind =] lemma mem_feasibleActionPairs_iff {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    {ab : (Fin (N + 1) → ℝ) × (Fin N → ℕ)} :
    ab ∈ feasibleActionPairs inst x ↔ IsFeasibleActionPair inst x ab.1 ab.2 := Iff.rfl

/-- Projected feasible action set `A(x)` of allocation vectors `a` admitting a valid vehicle
assignment `b` at pre-decision state `x`. -/
def feasibleActionSet (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) : Set (Fin (N + 1) → ℝ) :=
  {a | ∃ b, IsFeasibleActionPair inst x a b}

lemma feasibleActionSet_def (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) :
    feasibleActionSet inst x = {a | ∃ b, IsFeasibleActionPair inst x a b} := rfl
@[simp, grind =] lemma mem_feasibleActionSet_iff {inst : DIRPInstance N} {x a : Fin (N + 1) → ℝ} :
    a ∈ feasibleActionSet inst x ↔ ∃ b, IsFeasibleActionPair inst x a b := Iff.rfl
lemma fst_image_feasibleActionPairs (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) :
    Prod.fst '' feasibleActionPairs inst x = feasibleActionSet inst x := by
  ext a; simp [feasibleActionPairs, feasibleActionSet]

/-- The idle action-dispatch pair `(0, 0)` is feasible at every state `x ∈ stateSpace inst`. -/
theorem zero_mem_feasibleActionPairs {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) :
    ((0 : Fin (N + 1) → ℝ), (0 : Fin N → ℕ)) ∈ feasibleActionPairs inst x := by
  rw [mem_feasibleActionPairs_iff, isFeasibleActionPair_iff]
  exact ⟨by simpa using nonneg_of_mem_stateSpace hx 0,
    fun i ↦ by simpa using le_cap_of_mem_stateSpace hx i.succ,
    fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩

/-- The idle allocation `0` belongs to `feasibleActionSet inst x` whenever `x ∈ stateSpace inst`. -/
theorem zero_mem_feasibleActionSet {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) : (0 : Fin (N + 1) → ℝ) ∈ feasibleActionSet inst x :=
  ⟨0, zero_mem_feasibleActionPairs hx⟩
/-- `feasibleActionPairs inst x` is nonempty at every state `x ∈ stateSpace inst`. -/
theorem feasibleActionPairs_nonempty {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) : (feasibleActionPairs inst x).Nonempty :=
  ⟨(0, 0), zero_mem_feasibleActionPairs hx⟩
/-- `feasibleActionSet inst x` is nonempty at every state `x ∈ stateSpace inst`. -/
theorem feasibleActionSet_nonempty {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) : (feasibleActionSet inst x).Nonempty :=
  ⟨0, zero_mem_feasibleActionSet hx⟩
/-- Finite enumeration of fleet-feasible integer vehicle dispatch vectors `b : Fin N → ℕ`. -/
def feasibleVehicleFinset (N fleetSize : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.Iic fleetSize).filter
    (fun b ↦ ∑ i : Fin N, b i ≤ fleetSize)
@[simp, grind =] lemma mem_feasibleVehicleFinset_iff {fleetSize : ℕ} {b : Fin N → ℕ} :
    b ∈ feasibleVehicleFinset N fleetSize ↔ ∑ i : Fin N, b i ≤ fleetSize := by
  simp only [feasibleVehicleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  exact fun hsum j ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum

/-- The set of integer vehicle assignments respecting the fleet limit `q` is finite. -/
theorem finite_setOf_sum_vehicles_le (inst : DIRPInstance N) :
    {b : Fin N → ℕ | ∑ i : Fin N, b i ≤ inst.fleetSize}.Finite :=
  (feasibleVehicleFinset N inst.fleetSize).finite_toSet.subset
    fun _ hb ↦ mem_feasibleVehicleFinset_iff.mpr hb

/-- For fixed state `x` and vehicle assignment `b`, the continuous action fiber is closed. -/
theorem isClosed_feasibleActionFiber (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ)
    (b : Fin N → ℕ) : IsClosed {a : Fin (N + 1) → ℝ | IsFeasibleActionPair inst x a b} := by
  have h1 : IsClosed {a : Fin (N + 1) → ℝ | ∑ i : Fin (N + 1), a i ≤ x 0} :=
    isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  have h2 :
      IsClosed {a : Fin (N + 1) → ℝ | ∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin N ↦
      isClosed_le (continuous_const.add (continuous_apply i.succ)) continuous_const
  have h3 :
      IsClosed {a : Fin (N + 1) → ℝ | ∀ i : Fin N, a i.succ ≤ inst.vehicleCap * (b i : ℝ)} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin N ↦
      isClosed_le (continuous_apply i.succ) continuous_const
  have h4 : IsClosed {a : Fin (N + 1) → ℝ | ∑ i : Fin N, b i ≤ inst.fleetSize} := isClosed_const
  have h5 : IsClosed {a : Fin (N + 1) → ℝ | ∀ i : Fin (N + 1), 0 ≤ a i} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin (N + 1) ↦
      isClosed_le continuous_const (continuous_apply i)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- For fixed state `x` and vehicle assignment `b`, the continuous action fiber is compact. -/
theorem isCompact_feasibleActionFiber (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ)
    (b : Fin N → ℕ) : IsCompact {a : Fin (N + 1) → ℝ | IsFeasibleActionPair inst x a b} := by
  refine (isCompact_univ_pi fun _ : Fin (N + 1) ↦ isCompact_Icc (a := (0 : ℝ)) (b := x 0)
    ).of_isClosed_subset (isClosed_feasibleActionFiber inst x b) fun a ha ↦ ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  exact fun j ↦ ⟨ha.action_nonneg j, ha.action_le_supplier j⟩

/-- The feasible action set `feasibleActionSet inst x` is compact for every state vector `x`. -/
theorem isCompact_feasibleActionSet (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ) :
    IsCompact (feasibleActionSet inst x) := by
  have heq : feasibleActionSet inst x = ⋃ b ∈ feasibleVehicleFinset N inst.fleetSize,
      {a : Fin (N + 1) → ℝ | IsFeasibleActionPair inst x a b} := by
    ext a; simp only [mem_feasibleActionSet_iff, Set.mem_iUnion, mem_feasibleVehicleFinset_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.sum_vehicles_le, hb⟩, fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩⟩
  rw [heq]
  exact (feasibleVehicleFinset N inst.fleetSize).isCompact_biUnion
    fun b _ ↦ isCompact_feasibleActionFiber inst x b

/-- Any objective `F a b` continuous in `a` for each integer dispatch `b` attains a global minimum
on `feasibleActionPairs inst x` whenever nonempty. -/
theorem exists_isLeast_on_feasibleActionPairs (inst : DIRPInstance N)
    (x : Fin (N + 1) → ℝ) (hne : (feasibleActionPairs inst x).Nonempty)
    (F : (Fin (N + 1) → ℝ) → (Fin N → ℕ) → ℝ)
    (hcont : ∀ b : Fin N → ℕ, Continuous (fun a ↦ F a b)) :
    ∃ ab ∈ feasibleActionPairs inst x,
      IsLeast ((fun p ↦ F p.1 p.2) '' feasibleActionPairs inst x) (F ab.1 ab.2) := by
  classical
  let B : Finset (Fin N → ℕ) := (feasibleVehicleFinset N inst.fleetSize).filter
    (fun b ↦ {a : Fin (N + 1) → ℝ | IsFeasibleActionPair inst x a b}.Nonempty)
  have hBne : B.Nonempty := by
    rcases hne with ⟨⟨a0, b0⟩, hab0⟩
    exact ⟨b0, Finset.mem_filter.mpr ⟨mem_feasibleVehicleFinset_iff.mpr hab0.sum_vehicles_le,
      ⟨a0, hab0⟩⟩⟩
  have hfiberMin : ∀ b ∈ B, ∃ a, IsFeasibleActionPair inst x a b ∧
      ∀ a', IsFeasibleActionPair inst x a' b → F a b ≤ F a' b := by
    intro b hb
    obtain ⟨a, ha_mem, ha_min⟩ :=
      (isCompact_feasibleActionFiber inst x b).exists_isMinOn (Finset.mem_filter.mp hb).2
        (hcont b).continuousOn
    exact ⟨a, ha_mem, fun a' ha' ↦ isMinOn_iff.mp ha_min a' ha'⟩
  choose aOpt haOpt_feas haOpt_min using hfiberMin
  let g : (Fin N → ℕ) → ℝ := fun b ↦ if hb : b ∈ B then F (aOpt b hb) b else 0
  obtain ⟨bStar, hbStar, hbStar_min⟩ := B.exists_min_image g hBne
  refine ⟨(aOpt bStar hbStar, bStar), haOpt_feas bStar hbStar,
    ⟨(aOpt bStar hbStar, bStar), haOpt_feas bStar hbStar, rfl⟩, ?_⟩
  rintro _ ⟨⟨a', b'⟩, hab', rfl⟩
  have hb' : b' ∈ B := Finset.mem_filter.mpr
    ⟨mem_feasibleVehicleFinset_iff.mpr hab'.sum_vehicles_le, ⟨a', hab'⟩⟩
  have h1 : F (aOpt bStar hbStar) bStar ≤ F (aOpt b' hb') b' := by
    simpa [g, hbStar, hb'] using hbStar_min b' hb'
  exact h1.trans (haOpt_min b' hb' a' hab')

/-- For any objective `F a b` continuous in `a` for each `b`, its image on
`feasibleActionPairs inst x` is bounded below. -/
theorem bddBelow_image_feasibleActionPairs (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ)
    (F : (Fin (N + 1) → ℝ) → (Fin N → ℕ) → ℝ)
    (hcont : ∀ b : Fin N → ℕ, Continuous (fun a ↦ F a b)) :
    BddBelow ((fun p ↦ F p.1 p.2) '' feasibleActionPairs inst x) := by
  by_cases hne : (feasibleActionPairs inst x).Nonempty
  · obtain ⟨_, _, hLeast⟩ := exists_isLeast_on_feasibleActionPairs inst x hne F hcont
    exact hLeast.bddBelow
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact bddBelow_empty

/-- When `feasibleActionPairs inst x` is nonempty and `F` is continuous in `a`, the infimum
`sInf ((fun p ↦ F p.1 p.2) '' feasibleActionPairs inst x)` is attained at a feasible pair. -/
theorem exists_eq_sInf_on_feasibleActionPairs (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ)
    (hne : (feasibleActionPairs inst x).Nonempty) (F : (Fin (N + 1) → ℝ) → (Fin N → ℕ) → ℝ)
    (hcont : ∀ b : Fin N → ℕ, Continuous (fun a ↦ F a b)) :
    ∃ ab ∈ feasibleActionPairs inst x,
      F ab.1 ab.2 = sInf ((fun p ↦ F p.1 p.2) '' feasibleActionPairs inst x) := by
  obtain ⟨ab, hab, hLeast⟩ := exists_isLeast_on_feasibleActionPairs inst x hne F hcont
  exact ⟨ab, hab, hLeast.csInf_eq.symm⟩

/-- Closed-form minimal number of vehicles `⌈aᵢ / C⌉₊` needed to transport quantity `ai` with
per-vehicle capacity `C`. -/
noncomputable def minVehicles (C ai : ℝ) : ℕ := ⌈ai / C⌉₊

lemma minVehicles_def (C ai : ℝ) : minVehicles C ai = ⌈ai / C⌉₊ := rfl
@[simp, grind =] lemma minVehicles_zero (C : ℝ) : minVehicles C 0 = 0 := by simp [minVehicles]
lemma minVehicles_eq_zero_of_nonpos {C ai : ℝ} (hC : 0 < C) (hai : ai ≤ 0) :
    minVehicles C ai = 0 := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hai hC.le)
lemma le_mul_minVehicles {C ai : ℝ} (hC : 0 < C) : ai ≤ C * (minVehicles C ai : ℝ) := by
  rw [minVehicles_def, mul_comm, ← div_le_iff₀ hC]; exact Nat.le_ceil (ai / C)
lemma minVehicles_le_iff {C ai : ℝ} (hC : 0 < C) {bi : ℕ} :
    minVehicles C ai ≤ bi ↔ ai ≤ C * (bi : ℝ) := by
  rw [minVehicles_def, Nat.ceil_le, div_le_iff₀ hC, mul_comm]

/-- Any feasible pair `(a, b)` under `0 < inst.vehicleCap` uses at least `minVehicles` vehicles on
each customer route. -/
theorem minVehicles_le_of_isFeasibleActionPair {inst : DIRPInstance N}
    (hC : 0 < inst.vehicleCap) {x a : Fin (N + 1) → ℝ} {b : Fin N → ℕ}
    (hfeas : IsFeasibleActionPair inst x a b) (i : Fin N) :
    minVehicles inst.vehicleCap (a i.succ) ≤ b i :=
  (minVehicles_le_iff hC).mpr (hfeas.le_vehicleCap_mul i)

/-- Replacing `b` by `i ↦ minVehicles inst.vehicleCap (a i.succ)` preserves feasibility whenever
`0 < inst.vehicleCap`. -/
theorem isFeasibleActionPair_minVehicles {inst : DIRPInstance N}
    (hC : 0 < inst.vehicleCap) {x a : Fin (N + 1) → ℝ} {b : Fin N → ℕ}
    (hfeas : IsFeasibleActionPair inst x a b) :
    IsFeasibleActionPair inst x a (fun i ↦ minVehicles inst.vehicleCap (a i.succ)) :=
  ⟨hfeas.sum_le_supplier, hfeas.cust_le_cap, fun _ ↦ le_mul_minVehicles hC,
    (Finset.sum_le_sum fun i _ ↦ minVehicles_le_of_isFeasibleActionPair hC hfeas i).trans
      hfeas.sum_vehicles_le, hfeas.action_nonneg⟩

/-- Exact elimination of integer vehicle variables from `feasibleActionSet inst x` for
`0 < inst.vehicleCap` via minimal vehicle counts `minVehicles`. -/
theorem mem_feasibleActionSet_iff_minVehicles {inst : DIRPInstance N}
    (hC : 0 < inst.vehicleCap) {x a : Fin (N + 1) → ℝ} :
    a ∈ feasibleActionSet inst x ↔
      (∑ i : Fin (N + 1), a i ≤ x 0) ∧ (∀ i : Fin N, x i.succ + a i.succ ≤ inst.cap i.succ) ∧
        (∀ i : Fin (N + 1), 0 ≤ a i) ∧
        ∑ i : Fin N, minVehicles inst.vehicleCap (a i.succ) ≤ inst.fleetSize := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨hb.sum_le_supplier, hb.cust_le_cap, hb.action_nonneg,
      (Finset.sum_le_sum fun i _ ↦ minVehicles_le_of_isFeasibleActionPair hC hb i).trans
        hb.sum_vehicles_le⟩
  · rintro ⟨hsum, hcust, hnonneg, hfleet⟩
    exact ⟨fun i ↦ minVehicles inst.vehicleCap (a i.succ), hsum, hcust,
      fun _ ↦ le_mul_minVehicles hC, hfleet, hnonneg⟩

/-! ### 4. Immediate Action Cost, Post-Decision State, Stochasticity Cost, and Next State -/

/-- Positive part `u⁺ = max(u, 0)` of a real scalar. -/
noncomputable def posPart (u : ℝ) : ℝ := max u 0

/-- Negative part `u⁻ = max(-u, 0)` of a real scalar. -/
noncomputable def negPart (u : ℝ) : ℝ := max (-u) 0

lemma posPart_def (u : ℝ) : posPart u = max u 0 := rfl
lemma negPart_def (u : ℝ) : negPart u = max (-u) 0 := rfl
@[simp] lemma posPart_nonneg (u : ℝ) : 0 ≤ posPart u := le_max_right u 0
@[simp] lemma negPart_nonneg (u : ℝ) : 0 ≤ negPart u := le_max_right (-u) 0
@[simp, grind =] lemma posPart_zero : posPart 0 = 0 := max_self 0
@[simp, grind =] lemma negPart_zero : negPart 0 = 0 := by simp [negPart]
lemma le_posPart (u : ℝ) : u ≤ posPart u := le_max_left u 0
lemma neg_le_negPart (u : ℝ) : -u ≤ negPart u := le_max_left (-u) 0
lemma posPart_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPart u = u := max_eq_left hu
lemma posPart_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPart u = 0 := max_eq_right hu
lemma negPart_of_nonneg {u : ℝ} (hu : 0 ≤ u) : negPart u = 0 := max_eq_right (neg_nonpos.mpr hu)
lemma negPart_of_nonpos {u : ℝ} (hu : u ≤ 0) : negPart u = -u := max_eq_left (neg_nonneg.mpr hu)
lemma negPart_eq_posPart_neg (u : ℝ) : negPart u = posPart (-u) := rfl

/-- Jordan decomposition difference identity `u⁺ - u⁻ = u`. -/
@[simp, grind =] theorem posPart_sub_negPart (u : ℝ) : posPart u - negPart u = u := by
  rcases le_total 0 u with hu | hu <;>
    simp [posPart_of_nonneg, posPart_of_nonpos, negPart_of_nonneg, negPart_of_nonpos, hu]

/-- Jordan decomposition modulus identity `u⁺ + u⁻ = |u|`. -/
@[simp, grind =] theorem posPart_add_negPart (u : ℝ) : posPart u + negPart u = |u| := by
  rcases le_total 0 u with hu | hu
  · simp [posPart_of_nonneg hu, negPart_of_nonneg hu, abs_of_nonneg hu]
  · simp [posPart_of_nonpos hu, negPart_of_nonpos hu, abs_of_nonpos hu]

/-- `posPart` is continuous on `ℝ`. -/
theorem continuous_posPart : Continuous posPart := continuous_id.max continuous_const

/-- `negPart` is continuous on `ℝ`. -/
theorem continuous_negPart : Continuous negPart := continuous_neg.max continuous_const

/-- Per-vehicle round-trip dispatch cost `W + 2 w dᵢ` to customer `i`. -/
noncomputable def unitVehicleCost (inst : DIRPInstance N) (i : Fin N) : ℝ :=
  inst.fixedVehicleCost + 2 * inst.distCostRate * inst.dist i

lemma unitVehicleCost_def (inst : DIRPInstance N) (i : Fin N) :
    unitVehicleCost inst i = inst.fixedVehicleCost + 2 * inst.distCostRate * inst.dist i := rfl
lemma IsWellPosedDIRP.unitVehicleCost_nonneg {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) (i : Fin N) : 0 ≤ unitVehicleCost inst i :=
  add_nonneg hw.fixedVehicleCost_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hw.distCostRate_nonneg) (hw.dist_nonneg i))

/-- Customer transportation cost `cᵢᵀ(bᵢ) = bᵢ (W + 2 w dᵢ)` for dispatching `bi` vehicles. -/
noncomputable def transportCost (inst : DIRPInstance N) (i : Fin N) (bi : ℕ) : ℝ :=
  (bi : ℝ) * unitVehicleCost inst i

lemma transportCost_def (inst : DIRPInstance N) (i : Fin N) (bi : ℕ) :
    transportCost inst i bi = (bi : ℝ) * unitVehicleCost inst i := rfl
@[simp, grind =] lemma transportCost_zero (inst : DIRPInstance N) (i : Fin N) :
    transportCost inst i 0 = 0 := by simp [transportCost]
lemma IsWellPosedDIRP.transportCost_nonneg {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) (i : Fin N) (bi : ℕ) : 0 ≤ transportCost inst i bi :=
  mul_nonneg (Nat.cast_nonneg bi) (hw.unitVehicleCost_nonneg i)
lemma IsWellPosedDIRP.transportCost_mono {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) (i : Fin N) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    transportCost inst i b₁ ≤ transportCost inst i b₂ :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (hw.unitVehicleCost_nonneg i)

/-- Immediate action cost `c_x(a) = -ρ a₀ + ∑ᵢ cᵢᵀ(bᵢ)`. -/
noncomputable def actionCost (inst : DIRPInstance N) (a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) : ℝ :=
  -inst.salePrice * a 0 + ∑ i : Fin N, transportCost inst i (b i)

lemma actionCost_def (inst : DIRPInstance N) (a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) :
    actionCost inst a b = -inst.salePrice * a 0 + ∑ i : Fin N, transportCost inst i (b i) := rfl
@[simp, grind =] lemma actionCost_zero (inst : DIRPInstance N) : actionCost inst 0 0 = 0 := by
  simp [actionCost]
lemma continuous_actionCost_left (inst : DIRPInstance N) (b : Fin N → ℕ) :
    Continuous (fun a : Fin (N + 1) → ℝ ↦ actionCost inst a b) :=
  (continuous_const.mul (continuous_apply 0)).add continuous_const

/-- On a well-posed DIRP instance, replacing any feasible vehicle count `b` with `minVehicles`
weakly reduces `actionCost` without changing `a`. -/
theorem actionCost_minVehicles_le {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {x a : Fin (N + 1) → ℝ} {b : Fin N → ℕ} (hfeas : IsFeasibleActionPair inst x a b) :
    actionCost inst a (fun i ↦ minVehicles inst.vehicleCap (a i.succ)) ≤ actionCost inst a b := by
  rw [actionCost_def, actionCost_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    hw.transportCost_mono i (minVehicles_le_of_isFeasibleActionPair hw.vehicleCap_pos hfeas i)
  linarith

/-- Post-decision inventory vector `s(x, a)` after executing external sale `a 0` and customer
deliveries `a i.succ` from pre-decision state `x`. -/
noncomputable def postDecisionState (x a : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons (x 0 - ∑ i : Fin (N + 1), a i) (fun i ↦ x i.succ + a i.succ)

lemma postDecisionState_def (x a : Fin (N + 1) → ℝ) : postDecisionState x a =
    Fin.cons (x 0 - ∑ i : Fin (N + 1), a i) (fun i ↦ x i.succ + a i.succ) := rfl
@[simp, grind =] lemma postDecisionState_zero (x a : Fin (N + 1) → ℝ) :
    postDecisionState x a 0 = x 0 - ∑ i : Fin (N + 1), a i := rfl
@[simp, grind =] lemma postDecisionState_succ (x a : Fin (N + 1) → ℝ) (i : Fin N) :
    postDecisionState x a i.succ = x i.succ + a i.succ := rfl
@[simp, grind =] lemma postDecisionState_zero_action (x : Fin (N + 1) → ℝ) :
    postDecisionState x 0 = x := by ext j; refine Fin.cases ?_ ?_ j <;> simp

/-- Joint continuity of `(x, a) ↦ postDecisionState x a`. -/
theorem continuous_postDecisionState :
    Continuous
      (fun xa : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ postDecisionState xa.1 xa.2) := by
  refine continuous_pi fun j ↦ Fin.cases ?_ ?_ j
  · simp only [postDecisionState_zero]
    exact ((continuous_apply 0).comp continuous_fst).sub
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_snd)
  · intro i; simp only [postDecisionState_succ]
    exact ((continuous_apply i.succ).comp continuous_fst).add
      ((continuous_apply i.succ).comp continuous_snd)

/-- State-space invariance under feasible action execution. -/
theorem postDecisionState_mem_stateSpace {inst : DIRPInstance N}
    {x a : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst) (ha : a ∈ feasibleActionSet inst x) :
    postDecisionState x a ∈ stateSpace inst := by
  rcases ha with ⟨b, hb⟩; rw [mem_stateSpace_iff]; intro j; refine Fin.cases ?_ ?_ j
  · simp only [postDecisionState_zero]
    have h0 : 0 ≤ ∑ i : Fin (N + 1), a i := Finset.sum_nonneg fun i _ ↦ hb.action_nonneg i
    exact ⟨by linarith [hb.sum_le_supplier], by linarith [le_cap_of_mem_stateSpace hx 0]⟩
  · intro i; simp only [postDecisionState_succ]
    exact ⟨add_nonneg (nonneg_of_mem_stateSpace hx i.succ) (hb.action_nonneg i.succ),
      hb.cust_le_cap i⟩

/-- System-wide inventory conservation across the action step. -/
theorem sum_postDecisionState_add_sales (x a : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), postDecisionState x a i) + a 0 = ∑ i : Fin (N + 1), x i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ x]
  simp only [postDecisionState_zero, postDecisionState_succ, Fin.sum_univ_succ a,
    Finset.sum_add_distrib]; ring

/-- Any continuous post-decision value approximation `vHat` induces an objective
`c_x(a) + vHat(s(x, a))` attaining its minimum on `feasibleActionPairs inst x`. -/
theorem exists_isLeast_actionCost_add_on_feasibleActionPairs (inst : DIRPInstance N)
    (x : Fin (N + 1) → ℝ) (hne : (feasibleActionPairs inst x).Nonempty)
    (vHat : (Fin (N + 1) → ℝ) → ℝ) (hv : Continuous vHat) :
    ∃ ab ∈ feasibleActionPairs inst x,
      IsLeast
        ((fun p ↦ actionCost inst p.1 p.2 + vHat (postDecisionState x p.1)) ''
          feasibleActionPairs inst x)
        (actionCost inst ab.1 ab.2 + vHat (postDecisionState x ab.1)) :=
  exists_isLeast_on_feasibleActionPairs inst x hne
    (fun a b ↦ actionCost inst a b + vHat (postDecisionState x a)) fun b ↦
    (continuous_actionCost_left inst b).add
      (hv.comp (continuous_postDecisionState.comp (continuous_const.prodMk continuous_id)))

/-- Supplier end-of-period stochasticity cost `-ρ (s₀ + φ₀ - U₀)⁺ + h_s min(s₀ + φ₀, U₀)`. -/
noncomputable def supplierStochCost (inst : DIRPInstance N) (s0 φ0 : ℝ) : ℝ :=
  -inst.salePrice * posPart (s0 + φ0 - inst.cap 0) +
    inst.supplierHoldCost * min (s0 + φ0) (inst.cap 0)

lemma supplierStochCost_def (inst : DIRPInstance N) (s0 φ0 : ℝ) : supplierStochCost inst s0 φ0 =
    -inst.salePrice * posPart (s0 + φ0 - inst.cap 0) +
      inst.supplierHoldCost * min (s0 + φ0) (inst.cap 0) := rfl
lemma continuous_supplierStochCost (inst : DIRPInstance N) :
    Continuous (fun p : ℝ × ℝ ↦ supplierStochCost inst p.1 p.2) := by
  have hsum : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
  exact (continuous_const.mul (continuous_posPart.comp (hsum.sub continuous_const))).add
    (continuous_const.mul (hsum.min continuous_const))

/-- Single-customer end-of-period stochasticity cost `h_c (sᵢ - φᵢ)⁺ + ℓ (sᵢ - φᵢ)⁻`. -/
noncomputable def custStochCost (inst : DIRPInstance N) (si φi : ℝ) : ℝ :=
  inst.custHoldCost * posPart (si - φi) + inst.lostSalePenalty * negPart (si - φi)

lemma custStochCost_def (inst : DIRPInstance N) (si φi : ℝ) : custStochCost inst si φi =
    inst.custHoldCost * posPart (si - φi) + inst.lostSalePenalty * negPart (si - φi) := rfl
lemma IsWellPosedDIRP.custStochCost_nonneg {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) (si φi : ℝ) : 0 ≤ custStochCost inst si φi :=
  add_nonneg (mul_nonneg hw.custHoldCost_nonneg (posPart_nonneg _))
    (mul_nonneg hw.lostSalePenalty_nonneg (negPart_nonneg _))
lemma continuous_custStochCost (inst : DIRPInstance N) :
    Continuous (fun p : ℝ × ℝ ↦ custStochCost inst p.1 p.2) := by
  have hdiff : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  exact (continuous_const.mul (continuous_posPart.comp hdiff)).add
    (continuous_const.mul (continuous_negPart.comp hdiff))

/-- Total period stochasticity cost `c_s(φ)`. -/
noncomputable def stochCost (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) : ℝ :=
  supplierStochCost inst (s 0) (φ 0) + ∑ i : Fin N, custStochCost inst (s i.succ) (φ i.succ)

lemma stochCost_def (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) : stochCost inst s φ =
    supplierStochCost inst (s 0) (φ 0) + ∑ i : Fin N, custStochCost inst (s i.succ) (φ i.succ) :=
  rfl

/-- Joint continuity of `(s, φ) ↦ stochCost inst s φ`. -/
theorem continuous_stochCost (inst : DIRPInstance N) :
    Continuous
      (fun sφ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ stochCost inst sφ.1 sφ.2) := by
  have hcoord : ∀ j : Fin (N + 1),
      Continuous (fun sφ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ (sφ.1 j, sφ.2 j)) :=
    fun j ↦ ((continuous_apply j).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd)
  exact ((continuous_supplierStochCost inst).comp (hcoord 0)).add
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_custStochCost inst).comp (hcoord i.succ))

/-- Next-period pre-decision inventory vector `x'(s, φ)`. -/
noncomputable def nextPreDecisionState (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  Fin.cons (min (s 0 + φ 0) (inst.cap 0)) (fun i ↦ posPart (s i.succ - φ i.succ))

lemma nextPreDecisionState_def (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) :
    nextPreDecisionState inst s φ =
      Fin.cons (min (s 0 + φ 0) (inst.cap 0)) (fun i ↦ posPart (s i.succ - φ i.succ)) := rfl
@[simp, grind =] lemma nextPreDecisionState_zero (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) :
    nextPreDecisionState inst s φ 0 = min (s 0 + φ 0) (inst.cap 0) := rfl
@[simp, grind =] lemma nextPreDecisionState_succ (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ)
    (i : Fin N) : nextPreDecisionState inst s φ i.succ = posPart (s i.succ - φ i.succ) := rfl

/-- Joint continuity of `(s, φ) ↦ nextPreDecisionState inst s φ`. -/
theorem continuous_nextPreDecisionState (inst : DIRPInstance N) :
    Continuous
      (fun sφ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
        nextPreDecisionState inst sφ.1 sφ.2) := by
  refine continuous_pi fun j ↦ Fin.cases ?_ ?_ j
  · simp only [nextPreDecisionState_zero]
    exact (((continuous_apply 0).comp continuous_fst).add
      ((continuous_apply 0).comp continuous_snd)).min continuous_const
  · intro i; simp only [nextPreDecisionState_succ]
    exact continuous_posPart.comp
      (((continuous_apply i.succ).comp continuous_fst).sub
        ((continuous_apply i.succ).comp continuous_snd))

/-- State-space invariance under non-negative supply and demand realizations. -/
theorem nextPreDecisionState_mem_stateSpace {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {s φ : Fin (N + 1) → ℝ} (hs : s ∈ stateSpace inst)
    (hφ : ∀ i : Fin (N + 1), 0 ≤ φ i) :
    nextPreDecisionState inst s φ ∈ stateSpace inst := by
  rw [mem_stateSpace_iff]; intro j; refine Fin.cases ?_ ?_ j
  · simp only [nextPreDecisionState_zero]
    exact ⟨le_min (add_nonneg (nonneg_of_mem_stateSpace hs 0) (hφ 0)) (hw.cap_nonneg 0),
      min_le_right _ _⟩
  · intro i; simp only [nextPreDecisionState_succ]
    exact ⟨posPart_nonneg _, max_le (by linarith [le_cap_of_mem_stateSpace hs i.succ, hφ i.succ])
      (hw.cap_nonneg i.succ)⟩

/-- Full one-period state-space invariance combining action execution and realization. -/
theorem stageTransition_mem_stateSpace {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {x a φ : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst)
    (ha : a ∈ feasibleActionSet inst x) (hφ : ∀ i : Fin (N + 1), 0 ≤ φ i) :
    nextPreDecisionState inst (postDecisionState x a) φ ∈ stateSpace inst :=
  nextPreDecisionState_mem_stateSpace hw (postDecisionState_mem_stateSpace hx ha) hφ

/-- Supplier overflow conservation: `min(s₀ + φ₀, U₀) + (s₀ + φ₀ - U₀)⁺ = s₀ + φ₀`. -/
theorem nextPreDecisionState_zero_add_excess (inst : DIRPInstance N) (s φ : Fin (N + 1) → ℝ) :
    nextPreDecisionState inst s φ 0 + posPart (s 0 + φ 0 - inst.cap 0) = s 0 + φ 0 := by
  simp only [nextPreDecisionState_zero, posPart_def]
  rcases le_total (s 0 + φ 0) (inst.cap 0) with hle | hge
  · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
  · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]; ring

/-- Customer lost-sales balance: `(sᵢ - φᵢ)⁺ - (sᵢ - φᵢ)⁻ = sᵢ - φᵢ`. -/
theorem nextPreDecisionState_succ_sub_lostSales (inst : DIRPInstance N)
    (s φ : Fin (N + 1) → ℝ) (i : Fin N) :
    nextPreDecisionState inst s φ i.succ - negPart (s i.succ - φ i.succ) =
      s i.succ - φ i.succ := by simp [nextPreDecisionState_succ, posPart_sub_negPart]

end Parametric

/-! ### 5. Shared Pure-Value Structures for CRL, Lookahead CRL, and `(s, S)` Heuristics -/

/-- Online learner state `(c̄, w, z, s)` for Constrained Reinforcement Learning. -/
@[ext] structure CRLLearnerState (N d : ℕ) where
  /-- Running baseline estimate `c̄` of the expected cost per period. -/
  avgCost : ℝ
  /-- Linear value-approximation feature weight vector `w ∈ ℝ^d`. -/
  weights : Fin d → ℝ
  /-- Eligibility trace vector `z ∈ ℝ^d`. -/
  eligTrace : Fin d → ℝ
  /-- Current post-decision inventory state `s ∈ ℝ^{N+1}`. -/
  postState : Fin (N + 1) → ℝ

/-- Initial CRL learner state `(0, 0, 0, s₀)` starting from initial post-decision inventory `s0`. -/
noncomputable def initCRLLearnerState {N d : ℕ} (s0 : Fin (N + 1) → ℝ) : CRLLearnerState N d :=
  ⟨0, 0, 0, s0⟩
lemma initCRLLearnerState_def {N d : ℕ} (s0 : Fin (N + 1) → ℝ) :
    (initCRLLearnerState s0 : CRLLearnerState N d) = ⟨0, 0, 0, s0⟩ := rfl
@[simp, grind =] lemma initCRLLearnerState_avgCost {N d : ℕ} (s0 : Fin (N + 1) → ℝ) :
    (initCRLLearnerState s0 : CRLLearnerState N d).avgCost = 0 := rfl
@[simp, grind =] lemma initCRLLearnerState_weights {N d : ℕ} (s0 : Fin (N + 1) → ℝ) :
    (initCRLLearnerState s0 : CRLLearnerState N d).weights = 0 := rfl
@[simp, grind =] lemma initCRLLearnerState_eligTrace {N d : ℕ} (s0 : Fin (N + 1) → ℝ) :
    (initCRLLearnerState s0 : CRLLearnerState N d).eligTrace = 0 := rfl
@[simp, grind =] lemma initCRLLearnerState_postState {N d : ℕ} (s0 : Fin (N + 1) → ℝ) :
    (initCRLLearnerState s0 : CRLLearnerState N d).postState = s0 := rfl

/-- Decision variables of the two-stage `T`-period Lookahead CRL MIP over scenario set `Ω`. -/
@[ext] structure LCRLPlan (N T : ℕ) (Ω : Type*) where
  /-- First-stage allocation vector `a_i` at epoch `t = 0`. -/
  a0 : Fin (N + 1) → ℝ
  /-- First-stage integer vehicle counts `b_i` at epoch `t = 0`. -/
  b0 : Fin N → ℕ
  /-- Scenario-contingent lookahead allocation `a_{i, t, ω}` for epoch `t` and scenario `ω`. -/
  a : Fin T → Ω → Fin (N + 1) → ℝ
  /-- Scenario-contingent integer vehicle counts `b_{i, t, ω}` for epoch `t` and scenario `ω`. -/
  b : Fin T → Ω → Fin N → ℕ
  /-- Scenario-contingent pre-decision inventory `x_{i, t, ω}` for epoch `t` and scenario `ω`. -/
  x : Fin T → Ω → Fin (N + 1) → ℝ
  /-- Scenario-contingent customer lost-sales variables `η_{i, t, ω}`. -/
  η : Fin T → Ω → Fin N → ℝ
  /-- Terminal post-decision inventory `s'_{i, ω}` at the end of the lookahead horizon. -/
  sEnd : Ω → Fin (N + 1) → ℝ

/-- Zero-action baseline lookahead plan holding constant state `x0` across all lookahead epochs. -/
noncomputable def idleLCRLPlan {N T : ℕ} {Ω : Type*} (x0 : Fin (N + 1) → ℝ) : LCRLPlan N T Ω :=
  ⟨0, 0, 0, 0, fun _ _ ↦ x0, 0, fun _ ↦ x0⟩

/-- Integer reorder threshold `s` and order-up-to target `S` of a single-customer `(s, S)`
policy. -/
@[ext] structure SSPair where
  /-- Reorder threshold `s` triggering replenishment when inventory drops to or below `s`. -/
  sLevel : ℕ
  /-- Order-up-to target inventory level `S`. -/
  orderUpTo : ℕ

/-- Range condition `0 ≤ s < S ≤ Uᵢ` for a customer with integer storage capacity `Ui`. -/
def IsAdmissibleSSPair (Ui : ℕ) (p : SSPair) : Prop := p.sLevel < p.orderUpTo ∧ p.orderUpTo ≤ Ui
lemma isAdmissibleSSPair_def (Ui : ℕ) (p : SSPair) :
    IsAdmissibleSSPair Ui p = (p.sLevel < p.orderUpTo ∧ p.orderUpTo ≤ Ui) := rfl
@[simp, grind =] lemma isAdmissibleSSPair_iff {Ui : ℕ} {p : SSPair} :
    IsAdmissibleSSPair Ui p ↔ p.sLevel < p.orderUpTo ∧ p.orderUpTo ≤ Ui := Iff.rfl

/-- Pre-evaluated single-customer `(s, S)` candidate storing `(sᵢᵏ, Sᵢᵏ)`, `cᵢᵏ`, and `qᵢᵏ`. -/
@[ext] structure SSCandidate where
  /-- Underlying `(s, S)` threshold pair. -/
  pair : SSPair
  /-- Estimated per-period holding, lost-sales, and transport cost `cᵢᵏ`. -/
  estCost : ℝ
  /-- Estimated average number of vehicles `qᵢᵏ` dispatched per period. -/
  avgVehicles : ℝ

/-- Iterative threshold-search state `(q_MIP, ξ, bestCost, noImproveSteps)` of the `(s, S)`
selection heuristic. -/
@[ext] structure SSSearchState where
  /-- Current fleet-usage threshold `q_MIP` imposed in the policy-selection MIP. -/
  qMIP : ℝ
  /-- Current step size `ξ` subtracted from `q_MIP` after each iteration. -/
  stepSize : ℝ
  /-- Best simulated long-run per-period system cost observed so far. -/
  bestCost : ℝ
  /-- Number of consecutive iterations elapsed without improving `bestCost`. -/
  noImproveSteps : ℕ

/-- Initial `(s, S)` threshold-search state starting from `(q0, ξ0, c0, 0)`. -/
def initSSSearchState (q0 ξ0 c0 : ℝ) : SSSearchState := ⟨q0, ξ0, c0, 0⟩

/-! ### 6. Illustrative One-Period Trace and Computational Benchmark Instances -/

/-- Three-customer DIRP instance illustrating a single-period transition (`U = (18, 10, 10, 10)`,
`C = 4`, `q = 3`, `(W, w, h_s, h_c, ℓ, ρ) = (15, 1.5, 2, 4, 15, 2.5)`). -/
noncomputable def toyStageInstance : DIRPInstance 3 :=
  ⟨![18, 10, 10, 10], 4, 3, 15, 1.5, ![1, 2, 3], 2.5, 2, 4, 15⟩
/-- Initial pre-decision inventory vector `x = (13, 3, 4, 1)` of the illustrative stage example. -/
noncomputable def toyPreState : Fin 4 → ℝ := ![13, 3, 4, 1]
/-- Replenishment and external-sale action `a = (0, 6, 0, 4)` of the illustrative stage example. -/
noncomputable def toyAction : Fin 4 → ℝ := ![0, 6, 0, 4]
/-- Vehicle dispatch vector `b = (2, 0, 1)` of the illustrative single-stage example. -/
def toyVehicles : Fin 3 → ℕ := ![2, 0, 1]
/-- Supply and demand realization `φ = (16, 4, 5, 3)` of the illustrative single-stage example. -/
noncomputable def toyRealization : Fin 4 → ℝ := ![16, 4, 5, 3]

/-- `toyStageInstance` satisfies all physical and economic well-posedness conditions. -/
theorem isWellPosedDIRP_toyStageInstance : IsWellPosedDIRP toyStageInstance := by
  rw [isWellPosedDIRP_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [toyStageInstance],
    by norm_num [toyStageInstance], by norm_num [toyStageInstance],
    by norm_num [toyStageInstance], fun i ↦ by fin_cases i <;> norm_num [toyStageInstance],
    by norm_num [toyStageInstance], by norm_num [toyStageInstance],
    by norm_num [toyStageInstance], by norm_num [toyStageInstance]⟩
/-- The illustrative initial state `toyPreState = (13, 3, 4, 1)` lies in `stateSpace`. -/
theorem toyPreState_mem_stateSpace : toyPreState ∈ stateSpace toyStageInstance := by
  rw [mem_stateSpace_iff]; intro i; fin_cases i <;> norm_num [toyPreState, toyStageInstance]
/-- The illustrative action `a = (0, 6, 0, 4)` and dispatch `b = (2, 0, 1)` form a feasible pair. -/
theorem isFeasibleActionPair_toyStage :
    IsFeasibleActionPair toyStageInstance toyPreState toyAction toyVehicles := by
  rw [isFeasibleActionPair_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [toyPreState, toyAction, toyStageInstance],
    fun i ↦ by fin_cases i <;> norm_num [toyAction, toyVehicles, toyStageInstance],
    by decide, fun i ↦ by fin_cases i <;> norm_num [toyAction]⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]; norm_num [toyAction, toyPreState]
/-- `toyAction` belongs to `feasibleActionSet toyStageInstance toyPreState`. -/
theorem toyAction_mem_feasibleActionSet :
    toyAction ∈ feasibleActionSet toyStageInstance toyPreState :=
  ⟨toyVehicles, isFeasibleActionPair_toyStage⟩
/-- `toyVehicles = (2, 0, 1)` coincides with the minimal vehicle assignment `⌈aᵢ / C⌉₊`. -/
theorem toyVehicles_eq_minVehicles :
    toyVehicles = fun i ↦ minVehicles toyStageInstance.vehicleCap (toyAction i.succ) := by
  ext i; fin_cases i
  · symm; change ⌈(6 : ℝ) / 4⌉₊ = 2
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · simp [toyVehicles, toyAction, toyStageInstance]
  · symm; change ⌈(4 : ℝ) / 4⌉₊ = 1
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
/-- Exact immediate transportation and sales cost `c_x(a) = 60` on the illustrative trace. -/
theorem actionCost_toyStage : actionCost toyStageInstance toyAction toyVehicles = 60 := by
  simp only [actionCost, transportCost, unitVehicleCost, Fin.sum_univ_three, toyStageInstance,
    toyAction, toyVehicles]; norm_num
/-- Executing `toyAction` from `toyPreState` yields post-decision state `s = (3, 9, 4, 5)`. -/
theorem postDecisionState_toyStage : postDecisionState toyPreState toyAction = ![3, 9, 4, 5] := by
  ext j; refine Fin.cases ?_ ?_ j
  · simp only [postDecisionState_zero, Fin.sum_univ_succ, toyPreState, toyAction]; norm_num
  · intro i; fin_cases i <;> simp only [postDecisionState_succ, toyPreState, toyAction] <;> norm_num
/-- Forced external supplier sale `(3 + 16 - 18)⁺ = 1` on the illustrative trace. -/
theorem toyStage_supplierForcedSale :
    posPart (postDecisionState toyPreState toyAction 0 + toyRealization 0 -
      toyStageInstance.cap 0) = 1 := by
  rw [postDecisionState_toyStage]; norm_num [posPart, toyRealization, toyStageInstance]
/-- Customer 2 (`i = 2 : Fin 4`) lost sale `(4 - 5)⁻ = 1` on the illustrative trace. -/
theorem toyStage_custTwoLostSale :
    negPart (postDecisionState toyPreState toyAction 2 - toyRealization 2) = 1 := by
  rw [postDecisionState_toyStage]; norm_num [negPart, toyRealization]
/-- Next-period pre-decision state `x' = (18, 5, 0, 2)` on the illustrative trace. -/
theorem nextPreDecisionState_toyStage :
    nextPreDecisionState toyStageInstance (postDecisionState toyPreState toyAction)
      toyRealization = ![18, 5, 0, 2] := by
  rw [postDecisionState_toyStage]; ext j; refine Fin.cases ?_ ?_ j
  · simp only [nextPreDecisionState_zero, toyStageInstance, toyRealization]; norm_num
  · intro i
    fin_cases i <;> simp only [nextPreDecisionState_succ, posPart, toyRealization] <;> norm_num
/-- Exact end-of-period stochasticity cost `c_s(φ) = 76.5` on the illustrative trace. -/
theorem stochCost_toyStage :
    stochCost toyStageInstance (postDecisionState toyPreState toyAction) toyRealization = 76.5 := by
  rw [postDecisionState_toyStage]
  simp only [stochCost, supplierStochCost, custStochCost, posPart, negPart, Fin.sum_univ_three,
    toyStageInstance, toyRealization]; norm_num

/-- Small-scale value-iteration benchmark DIRP instance (`N = 3`, `q = 2`, demand means `3`,
`U = (13.5, 6, 6, 6)`, `C = 1.25 * 9 / 2 = 5.625`, `(W,w,h_s,h_c,ℓ,ρ) = (15,1.5,2,4,15,2.5)`). -/
noncomputable def viBenchmarkInstance : DIRPInstance 3 :=
  ⟨![13.5, 6, 6, 6], 5.625, 2, 15, 1.5, ![2, 4, 6], 2.5, 2, 4, 15⟩
/-- `viBenchmarkInstance` satisfies `IsWellPosedDIRP`. -/
theorem isWellPosedDIRP_viBenchmarkInstance : IsWellPosedDIRP viBenchmarkInstance := by
  rw [isWellPosedDIRP_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [viBenchmarkInstance],
    by norm_num [viBenchmarkInstance], by norm_num [viBenchmarkInstance],
    by norm_num [viBenchmarkInstance], fun i ↦ by fin_cases i <;> norm_num [viBenchmarkInstance],
    by norm_num [viBenchmarkInstance], by norm_num [viBenchmarkInstance],
    by norm_num [viBenchmarkInstance], by norm_num [viBenchmarkInstance]⟩
lemma viBenchmarkInstance_vehicleCap_eq :
    viBenchmarkInstance.vehicleCap = 1.25 * 9 / (viBenchmarkInstance.fleetSize : ℝ) := by
  norm_num [viBenchmarkInstance]

/-- Large-scale benchmark DIRP instance (`N = 9`, `q = 5`, demand means `9`, `U_i = 90`,
`U_0 = 202.5`, `C = 2 * 81 / 5 = 32.4`, `(W,w,h_s,h_c,ℓ,ρ) = (15,1.5,0.1,0.2,30,2.5)`). -/
noncomputable def largeBenchmarkInstance : DIRPInstance 9 :=
  ⟨Fin.cons 202.5 (fun _ ↦ 90), 32.4, 5, 15, 1.5, fun i ↦ (i.val + 1 : ℝ), 2.5, 0.1, 0.2, 30⟩
/-- `largeBenchmarkInstance` satisfies `IsWellPosedDIRP`. -/
theorem isWellPosedDIRP_largeBenchmarkInstance : IsWellPosedDIRP largeBenchmarkInstance := by
  rw [isWellPosedDIRP_iff]
  refine ⟨fun j ↦ Fin.cases (by norm_num [largeBenchmarkInstance])
    (fun _ ↦ by norm_num [largeBenchmarkInstance]) j,
    by norm_num [largeBenchmarkInstance], by norm_num [largeBenchmarkInstance],
    by norm_num [largeBenchmarkInstance], fun i ↦ by simp only [largeBenchmarkInstance]; positivity,
    by norm_num [largeBenchmarkInstance], by norm_num [largeBenchmarkInstance],
    by norm_num [largeBenchmarkInstance], by norm_num [largeBenchmarkInstance]⟩
lemma largeBenchmarkInstance_vehicleCap_eq :
    largeBenchmarkInstance.vehicleCap = 2 * 81 / (largeBenchmarkInstance.fleetSize : ℝ) := by
  norm_num [largeBenchmarkInstance]

/-- Concrete admissible `(s, S)` candidate on `toyStageInstance` (`0 ≤ 3 < 9 ≤ 10`). -/
noncomputable def toySSCandidate : SSCandidate := ⟨⟨3, 9⟩, 26, 0.75⟩
lemma isAdmissibleSSPair_toySSCandidate : IsAdmissibleSSPair 10 toySSCandidate.pair := by
  norm_num [IsAdmissibleSSPair, toySSCandidate]

end Papers.arxiv_2503_05276
