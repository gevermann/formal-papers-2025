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

public import Papers.arxiv_2503_05276.Defs
public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Heuristic Policies: `(s, S)` Selection and Power-of-Two Cyclic Scheduling

This module formalizes the two classical inventory-routing benchmark policies evaluated against
Constrained Reinforcement Learning (CRL) and Lookahead CRL (LCRL) for the Dynamic Inventory
Routing Problem (`arXiv:2503.05276`), under standard Lean axioms:

1. **Iterative `(s, S)`-policy selection heuristic**:
   - Exact finite enumeration `admissibleSSPairs` of integer reorder/order-up-to pairs satisfying
     `0 ≤ s < S ≤ Uᵢ`, exact cardinality `Uᵢ (Uᵢ + 1) / 2 = Nat.choose (Uᵢ + 1) 2`, single-customer
     replenishment rule `ssOrderQty` and post-replenishment stock `ssPostInventory`, and invariance
     of the pre-evaluation candidate count under changes to the vehicle fleet size `q`.
   - Multiple-choice knapsack MIP (`IsSSMIPBinarySolution`, `ssMIPBinaryObj`), exact equivalence
     with customerwise selection maps (`IsSSMIPSelection`, `ssMIPSelectionEquivBinary`), exact
     feasibility threshold characterization (`exists_isSSMIPBinarySolution_iff`), global minimum
     attainment, unconstrained customerwise optimality at the initial threshold `q_MIP`, feasible
     region and optimal-value antitonicity in `q_MIP`, adaptive threshold-search step dynamics
     (`ssSearchStep`, `ssSearchIter`) with finite-step infeasibility termination, and constructive
     proof on `viBenchmarkInstance` that expected vehicle usage strictly below `q` still admits
     strictly positive simultaneous fleet-overflow probability.
2. **Power-of-Two (PO2) cyclic replenishment heuristic and exact fleet theorem**:
   - Exact recursive `t`-period single-customer renewal-cycle expected holding, lost-sales, and
     replenishment transport cost (`po2CustomerIntervalCost`, `po2BestIntervalCost`), power-of-two
     interval set `po2Intervals`, PO2 multiple-choice MIP (`IsPO2MIPBinarySolution`, `po2MIPObj`),
     exact feasibility condition `N ≤ q * 2 ^ τ`, and verification across all nine large-scale
     benchmark configurations `(N, q) ∈ {9, 12, 15} × {4, 5, 6}` at `τ = 4`.
   - Universal reciprocal-interval density necessity (`sum_inv_le_of_isCyclicFleetSchedule`) for
     arbitrary positive integer periods and constructive dyadic sufficiency establishing the exact
     equivalence `(∃ r, IsCyclicFleetSchedule (fun i ↦ 2 ^ k i) q r) ↔ ∑ i, 1 / 2 ^ k i ≤ q`
     (`exists_isCyclicFleetSchedule_pow_two_iff`), together with Chinese Remainder Theorem coprime
     visit collisions (`exists_simultaneous_visit_of_coprime`) and the non-PO2 counterexample
     `![1, 2, 3]` at `q = 2` (`nonPO2_counterexample_one_two_three`).

## Main declarations

* `Papers.arxiv_2503_05276.admissibleSSPairs`, `Papers.arxiv_2503_05276.card_admissibleSSPairs`,
  `Papers.arxiv_2503_05276.totalAdmissibleSSPairs`, `Papers.arxiv_2503_05276.ssOrderQty`,
  `Papers.arxiv_2503_05276.ssPostInventory`: admissible `(s, S)` candidate enumeration, exact
  triangular cardinality, fleet-size independence, and single-customer replenishment stock bounds.
* `Papers.arxiv_2503_05276.IsSSMIPBinarySolution`, `Papers.arxiv_2503_05276.ssMIPBinaryObj`,
  `Papers.arxiv_2503_05276.IsSSMIPSelection`, `Papers.arxiv_2503_05276.indicatorOfSelection`,
  `Papers.arxiv_2503_05276.ssMIPSelectionEquivBinary`,
  `Papers.arxiv_2503_05276.exists_isSSMIPBinarySolution_iff`,
  `Papers.arxiv_2503_05276.exists_isLeast_ssMIPBinaryObj`,
  `Papers.arxiv_2503_05276.isLeast_at_initialQMIP`: `(s, S)` policy-selection MIP, selection-map
  equivalence, exact feasibility threshold, and initial-threshold optimality.
* `Papers.arxiv_2503_05276.ssSearchStep`, `Papers.arxiv_2503_05276.ssSearchIter`,
  `Papers.arxiv_2503_05276.qMIP_ssSearchIter_le`,
  `Papers.arxiv_2503_05276.exists_step_not_feasible_ssSearchIter`,
  `Papers.arxiv_2503_05276.viBenchmark_mean_lt_fleet_yet_positive_overflow`:
  adaptive `q_MIP` threshold-search dynamics and constructive mean-vs-realization fleet overflow.
* `Papers.arxiv_2503_05276.po2CustomerIntervalCost`,
  `Papers.arxiv_2503_05276.po2BestIntervalCost`, `Papers.arxiv_2503_05276.po2Exponents`,
  `Papers.arxiv_2503_05276.po2Intervals`, `Papers.arxiv_2503_05276.IsPO2MIPBinarySolution`,
  `Papers.arxiv_2503_05276.po2MIPObj`,
  `Papers.arxiv_2503_05276.exists_isPO2MIPBinarySolution_iff`: single-customer PO2 cycle expected
  cost and PO2 interval-assignment MIP.
* `Papers.arxiv_2503_05276.dailyVisitCount`, `Papers.arxiv_2503_05276.IsCyclicFleetSchedule`,
  `Papers.arxiv_2503_05276.sum_inv_le_of_isCyclicFleetSchedule`,
  `Papers.arxiv_2503_05276.exists_isCyclicFleetSchedule_pow_two_iff`,
  `Papers.arxiv_2503_05276.exists_cyclicFleetSchedule_of_isPO2MIPBinarySolution`,
  `Papers.arxiv_2503_05276.exists_simultaneous_visit_of_coprime`,
  `Papers.arxiv_2503_05276.nonPO2_counterexample_one_two_three`: combinatorial and
  number-theoretic theory of cyclic fleet schedules, constructive PO2 sufficiency, coprime
  collision theorem, and the `{1, 2, 3}` fleet-overflow counterexample.

## Source correspondence

* Section 5 (`\label{bench}`, lines 557–561) — overview of the `(s, S)` and PO2 heuristics.
* Section 5.1 (`\label{sect:SS}`, `\label{SSMIPStart}`–`\label{SSMIPEnd}`, Algorithm 2
  `\label{SSalgo}`, lines 564–611) — `admissibleSSPairs`, `ssOrderQty`, `ssPostInventory`,
  `IsSSMIPBinarySolution`, `ssMIPBinaryObj`, `isLeast_at_initialQMIP`, `ssSearchStep`,
  `ssSearchIter`, `viBenchmark_mean_lt_fleet_yet_positive_overflow`.
* Section 5.2 (`\label{sect:PO2}`, `\label{po2start}`–`\label{po2end}`, lines 630–648) —
  `po2CustomerIntervalCost`, `po2BestIntervalCost`, `po2Intervals`, `IsPO2MIPBinarySolution`,
  `IsCyclicFleetSchedule`, `sum_inv_le_of_isCyclicFleetSchedule`,
  `exists_isCyclicFleetSchedule_pow_two_iff`, `exists_simultaneous_visit_of_coprime`,
  `nonPO2_counterexample_one_two_three`.
* Section 6.3 (`\label{sec:SSPO2}`, Table 1 & line 976) and Appendix B (`\label{sec:instGen}`,
  lines 1320–1322) — `totalAdmissibleSSPairs_invariant_of_cap_eq`,
  `totalAdmissibleSSPairs_largeBenchmark`, `po2MIP_feasible_benchmark_grid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05276

/-! ### 1. Candidate `(s, S)` Enumeration, Replenishment Rule, and Fleet-Size Independence -/

/-- Exact finite set of all integer `(s, S)` pairs satisfying `0 ≤ s < S ≤ Ui` for a customer with
integer storage capacity `Ui`. -/
def admissibleSSPairs (Ui : ℕ) : Finset SSPair :=
  (Finset.range (Ui + 1)).disjiUnion
    (fun S ↦ (Finset.range S).map
      ⟨fun s ↦ (⟨s, S⟩ : SSPair),
        fun _ _ (h : (⟨_, S⟩ : SSPair) = ⟨_, S⟩) ↦ congrArg SSPair.sLevel h⟩)
    (by
      intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact hne (congrArg SSPair.orderUpTo heq).symm)

/-- Membership in `admissibleSSPairs Ui` characterizes `IsAdmissibleSSPair Ui p`. -/
@[simp, grind =] theorem mem_admissibleSSPairs_iff {Ui : ℕ} {p : SSPair} :
    p ∈ admissibleSSPairs Ui ↔ IsAdmissibleSSPair Ui p := by
  unfold admissibleSSPairs
  rw [Finset.mem_disjiUnion, isAdmissibleSSPair_iff]
  constructor
  · rintro ⟨S, hS, hp⟩
    rcases Finset.mem_map.mp hp with ⟨s, hs, rfl⟩
    exact ⟨Finset.mem_range.mp hs, Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)⟩
  · rintro ⟨hlt, hle⟩
    refine ⟨p.orderUpTo, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Finset.mem_map.mpr ?_⟩
    exact ⟨p.sLevel, Finset.mem_range.mpr hlt, SSPair.ext rfl rfl⟩

/-- `admissibleSSPairs 0` is empty because no integer pair satisfies `0 ≤ s < S ≤ 0`. -/
@[simp, grind =] theorem admissibleSSPairs_zero : admissibleSSPairs 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hadm := (isAdmissibleSSPair_iff.mp (mem_admissibleSSPairs_iff.mp hp))
  omega

/-- `admissibleSSPairs Ui` is nonempty if and only if the customer capacity satisfies `1 ≤ Ui`. -/
@[simp, grind =] theorem admissibleSSPairs_nonempty_iff {Ui : ℕ} :
    (admissibleSSPairs Ui).Nonempty ↔ 1 ≤ Ui := by
  constructor
  · rintro ⟨p, hp⟩
    have hadm := isAdmissibleSSPair_iff.mp (mem_admissibleSSPairs_iff.mp hp)
    omega
  · exact fun hUi ↦ ⟨⟨0, 1⟩, mem_admissibleSSPairs_iff.mpr
      (isAdmissibleSSPair_iff.mpr ⟨Nat.zero_lt_one, hUi⟩)⟩

/-- Exact cardinality of `admissibleSSPairs Ui`: there are `Ui * (Ui + 1) / 2` admissible integer
`(s, S)` pairs for storage capacity `Ui`. -/
theorem card_admissibleSSPairs (Ui : ℕ) :
    (admissibleSSPairs Ui).card = Ui * (Ui + 1) / 2 := by
  unfold admissibleSSPairs
  rw [Finset.card_disjiUnion]
  have hsum : (∑ S ∈ Finset.range (Ui + 1),
      ((Finset.range S).map ⟨fun s ↦ (⟨s, S⟩ : SSPair),
        fun _ _ (h : (⟨_, S⟩ : SSPair) = ⟨_, S⟩) ↦ congrArg SSPair.sLevel h⟩).card) =
      ∑ S ∈ Finset.range (Ui + 1), S :=
    Finset.sum_congr rfl fun S _ ↦ by rw [Finset.card_map, Finset.card_range]
  rw [hsum]; clear hsum
  induction Ui with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_mul_succ_self n with ⟨k, hk⟩
    have hk2 : n * (n + 1) = 2 * k := by omega
    have hk2' : (n + 1) * (n + 1 + 1) = 2 * (k + n + 1) := by linarith
    rw [hk2, hk2', Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    omega

/-- Binomial-coefficient form `(Ui + 1).choose 2` of the cardinality of `admissibleSSPairs Ui`. -/
theorem card_admissibleSSPairs_eq_choose (Ui : ℕ) :
    (admissibleSSPairs Ui).card = (Ui + 1).choose 2 := by
  rw [card_admissibleSSPairs, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Equivalence with the nested reorder-then-target loop `s ∈ [0, Ui)`, `S ∈ (s, Ui]`. -/
theorem sum_card_Ioc_eq_card_admissibleSSPairs (Ui : ℕ) :
    (∑ s ∈ Finset.range Ui, (Finset.Ioc s Ui).card) = (admissibleSSPairs Ui).card := by
  rw [card_admissibleSSPairs]
  induction Ui with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hcongr : (∑ s ∈ Finset.range n, (Finset.Ioc s (n + 1)).card) =
        ∑ s ∈ Finset.range n, ((Finset.Ioc s n).card + 1) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hlt : s < n := Finset.mem_range.mp hs
        rw [Nat.card_Ioc, Nat.card_Ioc]; omega
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul,
       mul_one, Nat.card_Ioc]
    rcases Nat.even_mul_succ_self n with ⟨k, hk⟩
    have hk2 : n * (n + 1) = 2 * k := by omega
    have hk2' : (n + 1) * (n + 1 + 1) = 2 * (k + n + 1) := by linarith
    rw [hk2, hk2', Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    omega

/-- Total number of single-customer `(s, S)` candidate simulations across all `N` customers. -/
def totalAdmissibleSSPairs {N : ℕ} (U : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, (admissibleSSPairs (U i)).card

lemma totalAdmissibleSSPairs_def {N : ℕ} (U : Fin N → ℕ) :
    totalAdmissibleSSPairs U = ∑ i : Fin N, (admissibleSSPairs (U i)).card := rfl

/-- Closed-form total candidate count `∑ i, U i * (U i + 1) / 2` across all `N` customers,
depending exclusively on the customer storage capacities `U`. -/
theorem totalAdmissibleSSPairs_eq_sum {N : ℕ} (U : Fin N → ℕ) :
    totalAdmissibleSSPairs U = ∑ i : Fin N, U i * (U i + 1) / 2 := by
  rw [totalAdmissibleSSPairs_def]
  exact Finset.sum_congr rfl fun i _ ↦ card_admissibleSSPairs (U i)

/-- Updating `fleetSize` on a `DIRPInstance` while keeping storage capacities, vehicle capacity,
distances, and unit economic parameters unchanged. -/
def withFleetSize {N : ℕ} (inst : DIRPInstance N) (qNew : ℕ) : DIRPInstance N :=
  { inst with fleetSize := qNew }

lemma withFleetSize_def {N : ℕ} (inst : DIRPInstance N) (qNew : ℕ) :
    withFleetSize inst qNew = { inst with fleetSize := qNew } := rfl
@[simp, grind =] lemma withFleetSize_cap {N : ℕ} (inst : DIRPInstance N) (qNew : ℕ) :
    (withFleetSize inst qNew).cap = inst.cap := rfl
@[simp, grind =] lemma withFleetSize_fleetSize {N : ℕ} (inst : DIRPInstance N) (qNew : ℕ) :
    (withFleetSize inst qNew).fleetSize = qNew := rfl

/-- Fleet-size independence of `(s, S)` candidate pre-evaluation: for any two DIRP instances
sharing integer customer capacities `U`, changing `fleetSize` leaves both customerwise candidate
sets `admissibleSSPairs (U i)` and total pre-evaluation count `totalAdmissibleSSPairs U`
unchanged. -/
theorem totalAdmissibleSSPairs_invariant_of_cap_eq {N : ℕ}
    (inst₁ inst₂ : DIRPInstance N) (U₁ U₂ : Fin N → ℕ)
    (hU₁ : ∀ i : Fin N, inst₁.cap i.succ = (U₁ i : ℝ))
    (hU₂ : ∀ i : Fin N, inst₂.cap i.succ = (U₂ i : ℝ))
    (hcap : ∀ i : Fin N, inst₁.cap i.succ = inst₂.cap i.succ) :
    U₁ = U₂ ∧
      (∀ i : Fin N, admissibleSSPairs (U₁ i) = admissibleSSPairs (U₂ i)) ∧
      totalAdmissibleSSPairs U₁ = totalAdmissibleSSPairs U₂ := by
  have hUeq : U₁ = U₂ := by
    ext i; exact Nat.cast_injective (by rw [← hU₁ i, hcap i, hU₂ i] : (U₁ i : ℝ) = (U₂ i : ℝ))
  subst hUeq; exact ⟨rfl, fun _ ↦ rfl, rfl⟩

/-- Concrete total `(s, S)` candidate count `36,855` on `largeBenchmarkInstance` (`N = 9`,
`U_i = 90`), independent of the fleet size `q`. -/
theorem totalAdmissibleSSPairs_largeBenchmark :
    totalAdmissibleSSPairs (fun _ : Fin 9 ↦ 90) = 36855 ∧
      ∀ qNew : ℕ, ∀ i : Fin 9,
        (withFleetSize largeBenchmarkInstance qNew).cap i.succ = (90 : ℝ) :=
  ⟨by rw [totalAdmissibleSSPairs_eq_sum]; decide, fun _ _ ↦ rfl⟩

/-- Single-customer `(s, S)` replenishment order quantity from pre-decision inventory `xi`: order
`S - xi` when `xi ≤ s`, and `0` otherwise. -/
def ssOrderQty (p : SSPair) (xi : ℕ) : ℕ :=
  if xi ≤ p.sLevel then p.orderUpTo - xi else 0

lemma ssOrderQty_def (p : SSPair) (xi : ℕ) :
    ssOrderQty p xi = if xi ≤ p.sLevel then p.orderUpTo - xi else 0 := rfl
lemma ssOrderQty_of_le {p : SSPair} {xi : ℕ} (h : xi ≤ p.sLevel) :
    ssOrderQty p xi = p.orderUpTo - xi := by
  rw [ssOrderQty_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
lemma ssOrderQty_of_gt {p : SSPair} {xi : ℕ} (h : p.sLevel < xi) :
    ssOrderQty p xi = 0 := by
  rw [ssOrderQty_def, ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)]

/-- Single-customer post-replenishment inventory `xi + ssOrderQty p xi` under unlimited supply and
vehicles. -/
def ssPostInventory (p : SSPair) (xi : ℕ) : ℕ := xi + ssOrderQty p xi

lemma ssPostInventory_def (p : SSPair) (xi : ℕ) :
    ssPostInventory p xi = xi + ssOrderQty p xi := rfl

/-- Below or at the reorder point `s`, an admissible `(s, S)` policy restores inventory to `S`. -/
theorem ssPostInventory_of_le {Ui : ℕ} {p : SSPair} (hadm : IsAdmissibleSSPair Ui p)
    {xi : ℕ} (h : xi ≤ p.sLevel) : ssPostInventory p xi = p.orderUpTo := by
  rw [isAdmissibleSSPair_iff] at hadm; rw [ssPostInventory_def, ssOrderQty_of_le h]; omega

/-- Strictly above the reorder point `s`, an `(s, S)` policy leaves inventory unchanged. -/
theorem ssPostInventory_of_gt {p : SSPair} {xi : ℕ} (h : p.sLevel < xi) :
    ssPostInventory p xi = xi := by
  rw [ssPostInventory_def, ssOrderQty_of_gt h, add_zero]

/-- For every admissible `(s, S)` pair and pre-decision inventory `xi ≤ Ui`, post-replenishment
inventory lies strictly above `s` and within the customer storage capacity `Ui`. -/
theorem ssPostInventory_bounds {Ui : ℕ} {p : SSPair} (hadm : IsAdmissibleSSPair Ui p)
    {xi : ℕ} (hxi : xi ≤ Ui) :
    p.sLevel < ssPostInventory p xi ∧ ssPostInventory p xi ≤ Ui := by
  rw [isAdmissibleSSPair_iff] at hadm
  rcases le_or_gt xi p.sLevel with hle | hgt
  · rw [ssPostInventory_def, ssOrderQty_of_le hle]; omega
  · rw [ssPostInventory_of_gt hgt]; exact ⟨hgt, hxi⟩

/-! ### 2. Multiple-Choice Knapsack MIP, Threshold Search, and Mean-vs-Realization Overflow -/

section SSMIP

variable {N : ℕ} {K : Fin N → Type*}

/-- Binary feasibility predicate for the `(s, S)` policy-selection multiple-choice knapsack MIP:
binary indicators `z i k ∈ {0, 1}`, exactly one candidate chosen per customer, and total average
vehicle usage bounded by `qMIP`. -/
def IsSSMIPBinarySolution [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ) (qMIP : ℝ)
    (z : ∀ i, K i → ℕ) : Prop :=
  (∀ i : Fin N, ∀ k : K i, z i k = 0 ∨ z i k = 1) ∧
    (∀ i : Fin N, ∑ k : K i, z i k = 1) ∧
    (∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ) ≤ qMIP)

lemma isSSMIPBinarySolution_def [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ) (qMIP : ℝ)
    (z : ∀ i, K i → ℕ) :
    IsSSMIPBinarySolution qUse qMIP z = ((∀ i : Fin N, ∀ k : K i, z i k = 0 ∨ z i k = 1) ∧
      (∀ i : Fin N, ∑ k : K i, z i k = 1) ∧
      (∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ) ≤ qMIP)) := rfl
@[simp, grind =] lemma isSSMIPBinarySolution_iff [∀ i, Fintype (K i)] {qUse : ∀ i, K i → ℝ}
    {qMIP : ℝ} {z : ∀ i, K i → ℕ} :
    IsSSMIPBinarySolution qUse qMIP z ↔ (∀ i : Fin N, ∀ k : K i, z i k = 0 ∨ z i k = 1) ∧
      (∀ i : Fin N, ∑ k : K i, z i k = 1) ∧
      (∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ) ≤ qMIP) := Iff.rfl
lemma IsSSMIPBinarySolution.binary [∀ i, Fintype (K i)] {qUse : ∀ i, K i → ℝ} {qMIP : ℝ}
    {z : ∀ i, K i → ℕ} (h : IsSSMIPBinarySolution qUse qMIP z) (i : Fin N) (k : K i) :
    z i k = 0 ∨ z i k = 1 := h.1 i k
lemma IsSSMIPBinarySolution.sum_eq_one [∀ i, Fintype (K i)] {qUse : ∀ i, K i → ℝ} {qMIP : ℝ}
    {z : ∀ i, K i → ℕ} (h : IsSSMIPBinarySolution qUse qMIP z) (i : Fin N) :
    ∑ k : K i, z i k = 1 := h.2.1 i
lemma IsSSMIPBinarySolution.usage_le [∀ i, Fintype (K i)] {qUse : ∀ i, K i → ℝ} {qMIP : ℝ}
    {z : ∀ i, K i → ℕ} (h : IsSSMIPBinarySolution qUse qMIP z) :
    ∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ) ≤ qMIP := h.2.2

/-- Total average vehicle usage `∑ i, ∑ k, qUse i k * z i k` of a binary indicator assignment. -/
noncomputable def ssMIPBinaryUsage [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ)
    (z : ∀ i, K i → ℕ) : ℝ := ∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ)

lemma ssMIPBinaryUsage_def [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ) (z : ∀ i, K i → ℕ) :
    ssMIPBinaryUsage qUse z = ∑ i : Fin N, ∑ k : K i, qUse i k * (z i k : ℝ) := rfl

/-- Objective value `∑ i, ∑ k, c i k * z i k` of the `(s, S)` policy-selection MIP. -/
noncomputable def ssMIPBinaryObj [∀ i, Fintype (K i)] (c : ∀ i, K i → ℝ)
    (z : ∀ i, K i → ℕ) : ℝ := ∑ i : Fin N, ∑ k : K i, c i k * (z i k : ℝ)

lemma ssMIPBinaryObj_def [∀ i, Fintype (K i)] (c : ∀ i, K i → ℝ) (z : ∀ i, K i → ℕ) :
    ssMIPBinaryObj c z = ∑ i : Fin N, ∑ k : K i, c i k * (z i k : ℝ) := rfl

/-- Selection-map formulation of the `(s, S)` MIP: choose one candidate `σ i : K i` per customer
with total average vehicle usage `∑ i, qUse i (σ i) ≤ qMIP`. -/
def IsSSMIPSelection (qUse : ∀ i, K i → ℝ) (qMIP : ℝ) (σ : ∀ i : Fin N, K i) : Prop :=
  ∑ i : Fin N, qUse i (σ i) ≤ qMIP

lemma isSSMIPSelection_def (qUse : ∀ i, K i → ℝ) (qMIP : ℝ) (σ : ∀ i : Fin N, K i) :
    IsSSMIPSelection qUse qMIP σ = (∑ i : Fin N, qUse i (σ i) ≤ qMIP) := rfl
@[simp, grind =] lemma isSSMIPSelection_iff {qUse : ∀ i, K i → ℝ} {qMIP : ℝ}
    {σ : ∀ i : Fin N, K i} :
    IsSSMIPSelection qUse qMIP σ ↔ ∑ i : Fin N, qUse i (σ i) ≤ qMIP := Iff.rfl

/-- Objective value `∑ i, c i (σ i)` of a customerwise candidate selection `σ`. -/
noncomputable def ssMIPSelectionObj (c : ∀ i, K i → ℝ) (σ : ∀ i : Fin N, K i) : ℝ :=
  ∑ i : Fin N, c i (σ i)

lemma ssMIPSelectionObj_def (c : ∀ i, K i → ℝ) (σ : ∀ i : Fin N, K i) :
    ssMIPSelectionObj c σ = ∑ i : Fin N, c i (σ i) := rfl

/-- Binary indicator array `z i k = [k = σ i]` induced by a selection map `σ`. -/
noncomputable def indicatorOfSelection (σ : ∀ i : Fin N, K i) (i : Fin N) (k : K i) : ℕ :=
  @ite ℕ (k = σ i) (Classical.propDecidable _) 1 0

lemma indicatorOfSelection_def (σ : ∀ i : Fin N, K i) (i : Fin N) (k : K i) :
    indicatorOfSelection σ i k = @ite ℕ (k = σ i) (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =] lemma indicatorOfSelection_self (σ : ∀ i : Fin N, K i) (i : Fin N) :
    indicatorOfSelection σ i (σ i) = 1 := by classical simp [indicatorOfSelection_def]
lemma indicatorOfSelection_of_ne {σ : ∀ i : Fin N, K i} {i : Fin N} {k : K i} (h : k ≠ σ i) :
    indicatorOfSelection σ i k = 0 := by classical simp [indicatorOfSelection_def, h]

/-- `indicatorOfSelection σ` preserves the weighted sum of any customerwise real functional. -/
theorem ssMIPBinaryObj_indicatorOfSelection [∀ i, Fintype (K i)] (f : ∀ i, K i → ℝ)
    (σ : ∀ i : Fin N, K i) :
    ssMIPBinaryObj f (indicatorOfSelection σ) = ssMIPSelectionObj f σ := by
  classical
  rw [ssMIPBinaryObj_def, ssMIPSelectionObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp [indicatorOfSelection_self]
  · intro k _ hne; simp [indicatorOfSelection_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem

/-- `indicatorOfSelection σ` preserves total average vehicle usage. -/
theorem ssMIPBinaryUsage_indicatorOfSelection [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ)
    (σ : ∀ i : Fin N, K i) :
    ssMIPBinaryUsage qUse (indicatorOfSelection σ) = ∑ i : Fin N, qUse i (σ i) :=
  ssMIPBinaryObj_indicatorOfSelection qUse σ

/-- `indicatorOfSelection` is injective on customerwise selection maps. -/
theorem indicatorOfSelection_injective :
    Function.Injective (indicatorOfSelection : (∀ i : Fin N, K i) → ∀ i, K i → ℕ) := by
  intro σ₁ σ₂ h; ext i; by_contra hne
  have h1 : indicatorOfSelection σ₁ i (σ₁ i) = indicatorOfSelection σ₂ i (σ₁ i) :=
    congrFun (congrFun h i) (σ₁ i)
  rw [indicatorOfSelection_self, indicatorOfSelection_of_ne hne] at h1
  exact one_ne_zero h1

/-- `indicatorOfSelection σ` satisfies `IsSSMIPBinarySolution` if and only if `σ` satisfies
`IsSSMIPSelection`. -/
@[grind =] theorem isSSMIPBinarySolution_indicatorOfSelection_iff [∀ i, Fintype (K i)]
    {qUse : ∀ i, K i → ℝ} {qMIP : ℝ} {σ : ∀ i : Fin N, K i} :
    IsSSMIPBinarySolution qUse qMIP (indicatorOfSelection σ) ↔ IsSSMIPSelection qUse qMIP σ := by
  classical
  rw [isSSMIPBinarySolution_iff, isSSMIPSelection_iff]
  have husage := ssMIPBinaryUsage_indicatorOfSelection qUse σ
  rw [ssMIPBinaryUsage_def] at husage; rw [husage]
  refine ⟨fun h ↦ h.2.2, fun hle ↦ ⟨fun i k ↦ ?_, fun i ↦ ?_, hle⟩⟩
  · by_cases hk : k = σ i
    · right; subst hk; exact indicatorOfSelection_self σ i
    · left; exact indicatorOfSelection_of_ne hk
  · rw [Finset.sum_eq_single (σ i)]
    · exact indicatorOfSelection_self σ i
    · intro k _ hne; exact indicatorOfSelection_of_ne hne
    · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem

private lemma exists_unique_one_of_sum_eq_one {α : Type*} [Fintype α] {v : α → ℕ}
    (hbin : ∀ k : α, v k = 0 ∨ v k = 1) (hsum : ∑ k : α, v k = 1) :
    ∃ k₀ : α, v k₀ = 1 ∧ ∀ k : α, k ≠ k₀ → v k = 0 := by
  classical
  have hex : ∃ k₀ : α, v k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∑ k : α, v k = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
    omega
  rcases hex with ⟨k₀, hk₀⟩
  have hk₀_one : v k₀ = 1 := (hbin k₀).resolve_left hk₀
  refine ⟨k₀, hk₀_one, fun k hne ↦ ?_⟩
  have herase := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)
  rw [hk₀_one, hsum] at herase
  have hrest : ∑ x ∈ Finset.univ.erase k₀, v x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)

/-- Every feasible binary solution of the `(s, S)` MIP arises from a unique selection map `σ`
preserving both total vehicle usage and MIP objective value. -/
theorem exists_selection_of_isSSMIPBinarySolution [∀ i, Fintype (K i)]
    {qUse : ∀ i, K i → ℝ} {qMIP : ℝ} {z : ∀ i, K i → ℕ}
    (hz : IsSSMIPBinarySolution qUse qMIP z) (c : ∀ i, K i → ℝ) :
    ∃ σ : ∀ i : Fin N, K i, z = indicatorOfSelection σ ∧
      IsSSMIPSelection qUse qMIP σ ∧ ssMIPBinaryObj c z = ssMIPSelectionObj c σ := by
  choose σ hσ_one hσ_zero using fun i ↦
    exists_unique_one_of_sum_eq_one (hz.binary i) (hz.sum_eq_one i)
  have hzeq : z = indicatorOfSelection σ := by
    ext i k
    by_cases hk : k = σ i
    · subst hk; rw [hσ_one i, indicatorOfSelection_self]
    · rw [hσ_zero i k hk, indicatorOfSelection_of_ne hk]
  exact ⟨σ, hzeq, isSSMIPBinarySolution_indicatorOfSelection_iff.mp (hzeq ▸ hz),
    by rw [hzeq, ssMIPBinaryObj_indicatorOfSelection]⟩

/-- Canonical bijection between feasible selection maps and feasible binary MIP solutions. -/
noncomputable def ssMIPSelectionEquivBinary [∀ i, Fintype (K i)] (qUse : ∀ i, K i → ℝ)
    (qMIP : ℝ) :
    {σ : ∀ i : Fin N, K i // IsSSMIPSelection qUse qMIP σ} ≃
      {z : ∀ i, K i → ℕ // IsSSMIPBinarySolution qUse qMIP z} where
  toFun σ := ⟨indicatorOfSelection σ.1, isSSMIPBinarySolution_indicatorOfSelection_iff.mpr σ.2⟩
  invFun z := ⟨Classical.choose (exists_selection_of_isSSMIPBinarySolution z.2 qUse),
    (Classical.choose_spec (exists_selection_of_isSSMIPBinarySolution z.2 qUse)).2.1⟩
  left_inv σ := by
    ext1; apply indicatorOfSelection_injective
    exact (Classical.choose_spec (exists_selection_of_isSSMIPBinarySolution
      (isSSMIPBinarySolution_indicatorOfSelection_iff.mpr σ.2) qUse)).1.symm
  right_inv z := by
    ext1; exact (Classical.choose_spec (exists_selection_of_isSSMIPBinarySolution z.2 qUse)).1.symm

@[simp, grind =] lemma ssMIPSelectionEquivBinary_obj [∀ i, Fintype (K i)]
    (c qUse : ∀ i, K i → ℝ) (qMIP : ℝ)
    (σ : {σ : ∀ i : Fin N, K i // IsSSMIPSelection qUse qMIP σ}) :
    ssMIPBinaryObj c (ssMIPSelectionEquivBinary qUse qMIP σ).1 = ssMIPSelectionObj c σ.1 :=
  ssMIPBinaryObj_indicatorOfSelection c σ.1

/-- Minimum achievable total vehicle usage `∑ i, min_k qUse i k` across nonempty candidate sets. -/
noncomputable def minTotalVehicleUsage [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (qUse : ∀ i, K i → ℝ) : ℝ :=
  ∑ i : Fin N, Finset.univ.inf' Finset.univ_nonempty (qUse i)

lemma minTotalVehicleUsage_def [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (qUse : ∀ i, K i → ℝ) :
    minTotalVehicleUsage qUse = ∑ i : Fin N, Finset.univ.inf' Finset.univ_nonempty (qUse i) := rfl

/-- Exact feasibility threshold characterization of the `(s, S)` MIP: when each customer has at
least one candidate, a feasible binary solution exists if and only if
`∑ i, Finset.univ.inf' Finset.univ_nonempty (qUse i) ≤ qMIP`. -/
theorem exists_isSSMIPBinarySolution_iff [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (qUse : ∀ i, K i → ℝ) (qMIP : ℝ) :
    (∃ z : ∀ i, K i → ℕ, IsSSMIPBinarySolution qUse qMIP z) ↔
      ∑ i : Fin N, Finset.univ.inf' Finset.univ_nonempty (qUse i) ≤ qMIP := by
  constructor
  · rintro ⟨z, hz⟩
    rcases exists_selection_of_isSSMIPBinarySolution hz qUse with ⟨σ, _, hσ, _⟩
    exact (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le (qUse i) (Finset.mem_univ (σ i))).trans
      (isSSMIPSelection_iff.mp hσ)
  · intro hle
    choose σ _ hσ_eq using fun i ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty (qUse i)
    refine ⟨indicatorOfSelection σ, isSSMIPBinarySolution_indicatorOfSelection_iff.mpr ?_⟩
    rw [isSSMIPSelection_iff]; simpa [← hσ_eq] using hle

/-- Whenever the `(s, S)` MIP is feasible, its objective `ssMIPBinaryObj c` attains a global
minimum on the set of feasible binary solutions. -/
theorem exists_isLeast_ssMIPBinaryObj [∀ i, Fintype (K i)] (c qUse : ∀ i, K i → ℝ) (qMIP : ℝ)
    (hfeas : ∃ z : ∀ i, K i → ℕ, IsSSMIPBinarySolution qUse qMIP z) :
    ∃ zStar : ∀ i, K i → ℕ, IsSSMIPBinarySolution qUse qMIP zStar ∧
      IsLeast (ssMIPBinaryObj c '' {z | IsSSMIPBinarySolution qUse qMIP z})
        (ssMIPBinaryObj c zStar) := by
  classical
  rcases hfeas with ⟨z₀, hz₀⟩
  rcases exists_selection_of_isSSMIPBinarySolution hz₀ c with ⟨σ₀, _, hσ₀, _⟩
  let S : Finset (∀ i : Fin N, K i) := Finset.univ.filter (IsSSMIPSelection qUse qMIP)
  obtain ⟨σStar, hσStar_mem, hσStar_min⟩ := S.exists_min_image (ssMIPSelectionObj c)
    ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩⟩
  have hzStar : IsSSMIPBinarySolution qUse qMIP (indicatorOfSelection σStar) :=
    isSSMIPBinarySolution_indicatorOfSelection_iff.mpr (Finset.mem_filter.mp hσStar_mem).2
  refine ⟨indicatorOfSelection σStar, hzStar, ⟨indicatorOfSelection σStar, hzStar, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases exists_selection_of_isSSMIPBinarySolution hz c with ⟨σ, _, hσ, hobj⟩
  rw [hobj, ssMIPBinaryObj_indicatorOfSelection]
  exact hσStar_min σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)

/-- Initial-threshold global optimality: if `σ0` minimizes `c i` customerwise, then at the initial
threshold `qMIP0 = ∑ i, qUse i (σ0 i)`, `indicatorOfSelection σ0` is feasible and achieves the
unconstrained customerwise minimum `∑ i, c i (σ0 i)` over all MIP solutions at any threshold. -/
theorem isLeast_at_initialQMIP [∀ i, Fintype (K i)] (c qUse : ∀ i, K i → ℝ)
    (σ0 : ∀ i : Fin N, K i) (hmin : ∀ i : Fin N, ∀ k : K i, c i (σ0 i) ≤ c i k) :
    IsSSMIPBinarySolution qUse (∑ i : Fin N, qUse i (σ0 i)) (indicatorOfSelection σ0) ∧
      IsLeast (ssMIPBinaryObj c '' {z | IsSSMIPBinarySolution qUse (∑ i : Fin N, qUse i (σ0 i)) z})
        (∑ i : Fin N, c i (σ0 i)) ∧
      ∀ (qMIP : ℝ) (z : ∀ i, K i → ℕ),
        IsSSMIPBinarySolution qUse qMIP z → ∑ i : Fin N, c i (σ0 i) ≤ ssMIPBinaryObj c z := by
  have hfeas0 :
      IsSSMIPBinarySolution qUse (∑ i : Fin N, qUse i (σ0 i)) (indicatorOfSelection σ0) :=
    isSSMIPBinarySolution_indicatorOfSelection_iff.mpr (isSSMIPSelection_iff.mpr le_rfl)
  have hglobal : ∀ (qMIP : ℝ) (z : ∀ i, K i → ℕ),
      IsSSMIPBinarySolution qUse qMIP z → ∑ i : Fin N, c i (σ0 i) ≤ ssMIPBinaryObj c z := by
    intro qMIP z hz
    rcases exists_selection_of_isSSMIPBinarySolution hz c with ⟨σ, _, _, hobj⟩
    rw [hobj, ssMIPSelectionObj_def]; exact Finset.sum_le_sum fun i _ ↦ hmin i (σ i)
  exact ⟨hfeas0, ⟨⟨indicatorOfSelection σ0, hfeas0, ssMIPBinaryObj_indicatorOfSelection c σ0⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact hglobal _ z hz⟩, hglobal⟩

/-- Monotonicity of the feasible region in `qMIP`: lowering the vehicle usage threshold shrinks
the set of feasible binary MIP solutions. -/
theorem isSSMIPBinarySolution_mono_qMIP [∀ i, Fintype (K i)] {qUse : ∀ i, K i → ℝ}
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) {z : ∀ i, K i → ℕ} (hz : IsSSMIPBinarySolution qUse q₁ z) :
    IsSSMIPBinarySolution qUse q₂ z :=
  ⟨hz.binary, hz.sum_eq_one, hz.usage_le.trans hq⟩

/-- Antitonicity of the optimal MIP value in `qMIP`: lowering `qMIP` from `q₂` to `q₁` (`q₁ ≤ q₂`)
never decreases the minimum objective value. -/
theorem ssMIPOptVal_antitone_qMIP [∀ i, Fintype (K i)] (c qUse : ∀ i, K i → ℝ)
    {q₁ q₂ v₁ v₂ : ℝ} (hq : q₁ ≤ q₂)
    (hLeast₁ : IsLeast (ssMIPBinaryObj c '' {z | IsSSMIPBinarySolution qUse q₁ z}) v₁)
    (hLeast₂ : IsLeast (ssMIPBinaryObj c '' {z | IsSSMIPBinarySolution qUse q₂ z}) v₂) :
    v₂ ≤ v₁ := by
  rcases hLeast₁.1 with ⟨z₁, hz₁, rfl⟩
  exact hLeast₂.2 ⟨z₁, isSSMIPBinarySolution_mono_qMIP hq hz₁, rfl⟩

/-- Specialization of the `(s, S)` MIP directly to pre-evaluated `SSCandidate` records. -/
theorem exists_isSSMIPBinarySolution_candidates_iff [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (cand : ∀ i : Fin N, K i → SSCandidate) (qMIP : ℝ) :
    (∃ z : ∀ i, K i → ℕ, IsSSMIPBinarySolution (fun i k ↦ (cand i k).avgVehicles) qMIP z) ↔
      ∑ i : Fin N, Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (cand i k).avgVehicles) ≤ qMIP :=
  exists_isSSMIPBinarySolution_iff (fun i k ↦ (cand i k).avgVehicles) qMIP

end SSMIP

/-! ### 3. Adaptive `q_MIP` Threshold-Search Dynamics and Mean-vs-Realization Overflow -/

@[simp, grind =] lemma initSSSearchState_qMIP (q0 ξ0 c0 : ℝ) :
    (initSSSearchState q0 ξ0 c0).qMIP = q0 := rfl
@[simp, grind =] lemma initSSSearchState_stepSize (q0 ξ0 c0 : ℝ) :
    (initSSSearchState q0 ξ0 c0).stepSize = ξ0 := rfl
@[simp, grind =] lemma initSSSearchState_bestCost (q0 ξ0 c0 : ℝ) :
    (initSSSearchState q0 ξ0 c0).bestCost = c0 := rfl
@[simp, grind =] lemma initSSSearchState_noImproveSteps (q0 ξ0 c0 : ℝ) :
    (initSSSearchState q0 ξ0 c0).noImproveSteps = 0 := rfl

/-- Single adaptive step update of the `(s, S)` threshold search: if `obsCost < st.bestCost`,
multiply step size by `m`, update `bestCost := obsCost`, and reset `noImproveSteps := 0`;
otherwise reset step size to `ξ0`, retain `bestCost`, and increment `noImproveSteps`, then
subtract the new step size from `qMIP`. -/
noncomputable def ssSearchStep (ξ0 m obsCost : ℝ) (st : SSSearchState) : SSSearchState :=
  let step' := if obsCost < st.bestCost then m * st.stepSize else ξ0
  ⟨st.qMIP - step', step',
    if obsCost < st.bestCost then obsCost else st.bestCost,
    if obsCost < st.bestCost then 0 else st.noImproveSteps + 1⟩

lemma ssSearchStep_def (ξ0 m obsCost : ℝ) (st : SSSearchState) :
    ssSearchStep ξ0 m obsCost st =
      ⟨st.qMIP - if obsCost < st.bestCost then m * st.stepSize else ξ0,
        if obsCost < st.bestCost then m * st.stepSize else ξ0,
        if obsCost < st.bestCost then obsCost else st.bestCost,
        if obsCost < st.bestCost then 0 else st.noImproveSteps + 1⟩ := rfl

/-- Iteration operator coupling `ssSearchStep` with a simulated system-cost evaluator `evalCost`. -/
noncomputable def ssSearchIter (ξ0 m : ℝ) (evalCost : SSSearchState → ℝ)
    (st : SSSearchState) : SSSearchState := ssSearchStep ξ0 m (evalCost st) st

lemma ssSearchIter_def (ξ0 m : ℝ) (evalCost : SSSearchState → ℝ) (st : SSSearchState) :
    ssSearchIter ξ0 m evalCost st = ssSearchStep ξ0 m (evalCost st) st := rfl

/-- Step-size lower-bound invariant `ξ0 ≤ st.stepSize` preserved across one `ssSearchStep`
whenever `0 < ξ0` and `1 < m`. -/
theorem stepSize_le_ssSearchStep {ξ0 m obsCost : ℝ} (hξ0 : 0 < ξ0) (hm : 1 < m)
    {st : SSSearchState} (hst : ξ0 ≤ st.stepSize) :
    ξ0 ≤ (ssSearchStep ξ0 m obsCost st).stepSize := by
  rw [ssSearchStep_def]; split_ifs
  · exact (one_mul ξ0).symm.trans_le (mul_le_mul hm.le hst hξ0.le (by linarith))
  · exact le_rfl

/-- `qMIP` decreases by at least `ξ0` in every `ssSearchStep` when `0 < ξ0`, `1 < m`, and
`ξ0 ≤ st.stepSize`. -/
theorem qMIP_ssSearchStep_le {ξ0 m obsCost : ℝ} (hξ0 : 0 < ξ0) (hm : 1 < m)
    {st : SSSearchState} (hst : ξ0 ≤ st.stepSize) :
    (ssSearchStep ξ0 m obsCost st).qMIP ≤ st.qMIP - ξ0 := by
  have hstep := stepSize_le_ssSearchStep (obsCost := obsCost) hξ0 hm hst
  rw [ssSearchStep_def] at hstep ⊢; linarith

/-- Running `bestCost` is non-increasing across every `ssSearchStep`. -/
theorem bestCost_ssSearchStep_le (ξ0 m obsCost : ℝ) (st : SSSearchState) :
    (ssSearchStep ξ0 m obsCost st).bestCost ≤ st.bestCost ∧
      (ssSearchStep ξ0 m obsCost st).bestCost ≤ obsCost := by
  rw [ssSearchStep_def]; split_ifs with hlt
  · exact ⟨hlt.le, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_gt hlt⟩

/-- Across `t` iterations of `ssSearchIter`, the step-size invariant `ξ0 ≤ stepSize` holds and
`qMIP` decreases by at least `t * ξ0`. -/
theorem qMIP_ssSearchIter_le {ξ0 m : ℝ} (hξ0 : 0 < ξ0) (hm : 1 < m)
    (evalCost : SSSearchState → ℝ) {st0 : SSSearchState} (hst0 : ξ0 ≤ st0.stepSize) (t : ℕ) :
    ξ0 ≤ ((ssSearchIter ξ0 m evalCost)^[t] st0).stepSize ∧
      ((ssSearchIter ξ0 m evalCost)^[t] st0).qMIP ≤ st0.qMIP - (t : ℝ) * ξ0 := by
  induction t with
  | zero => simp [hst0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ssSearchIter_def]
    refine ⟨stepSize_le_ssSearchStep hξ0 hm ih.1, ?_⟩
    have hdec := qMIP_ssSearchStep_le (obsCost := evalCost ((ssSearchIter ξ0 m evalCost)^[n] st0))
      hξ0 hm ih.1
    push_cast; linarith [ih.2]

/-- Specialization of `qMIP_ssSearchIter_le` to `t` iterates of `ssSearchStep ξ0 m obsCost`. -/
theorem qMIP_iterate_ssSearchStep_le {ξ0 m obsCost : ℝ} (hξ0 : 0 < ξ0) (hm : 1 < m)
    {st0 : SSSearchState} (hst0 : ξ0 ≤ st0.stepSize) (t : ℕ) :
    ξ0 ≤ ((ssSearchStep ξ0 m obsCost)^[t] st0).stepSize ∧
      ((ssSearchStep ξ0 m obsCost)^[t] st0).qMIP ≤ st0.qMIP - (t : ℝ) * ξ0 :=
  qMIP_ssSearchIter_le hξ0 hm (fun _ ↦ obsCost) hst0 t

/-- Finite-step MIP infeasibility under adaptive threshold reduction: if `0 < ξ0`, `1 < m`,
`ξ0 ≤ st0.stepSize`, and all candidate average vehicle usages are non-negative, then in at most
`⌊st0.qMIP / ξ0⌋₊ + 1` iterations `qMIP` drops strictly below the minimum feasible vehicle usage. -/
theorem exists_step_not_feasible_ssSearchIter {N : ℕ} {K : Fin N → Type*}
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] {qUse : ∀ i, K i → ℝ}
    (hqUse : ∀ i : Fin N, ∀ k : K i, 0 ≤ qUse i k) {ξ0 m : ℝ} (hξ0 : 0 < ξ0) (hm : 1 < m)
    (evalCost : SSSearchState → ℝ) {st0 : SSSearchState} (hst0 : ξ0 ≤ st0.stepSize) :
    ∃ t : ℕ, t ≤ ⌊st0.qMIP / ξ0⌋₊ + 1 ∧
      ¬ ∃ z : ∀ i, K i → ℕ,
        IsSSMIPBinarySolution qUse ((ssSearchIter ξ0 m evalCost)^[t] st0).qMIP z := by
  refine ⟨⌊st0.qMIP / ξ0⌋₊ + 1, le_rfl, ?_⟩
  rw [exists_isSSMIPBinarySolution_iff]
  have hmin_nonneg : 0 ≤ ∑ i : Fin N, Finset.univ.inf' Finset.univ_nonempty (qUse i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hqUse i k
  have hdec := (qMIP_ssSearchIter_le hξ0 hm evalCost hst0 (⌊st0.qMIP / ξ0⌋₊ + 1)).2
  have hlt : st0.qMIP < ((⌊st0.qMIP / ξ0⌋₊ + 1 : ℕ) : ℝ) * ξ0 := by
    push_cast; exact (div_lt_iff₀ hξ0).mp (Nat.lt_floor_add_one (st0.qMIP / ξ0))
  linarith

/-- Customer vehicle dispatch triggered on `viBenchmarkInstance` (`N = 3`, `q = 2`, `U_i = 6`,
`C = 5.625`) under admissible `(s, S)` pair `(2, 5)` when customer `i` enters the period at
pre-decision inventory `2` (if `ω i = true`) or `4` (if `ω i = false`). -/
noncomputable def viOverflowDispatch (ω : Fin 3 → Bool) (i : Fin 3) : ℕ :=
  minVehicles viBenchmarkInstance.vehicleCap (ssOrderQty ⟨2, 5⟩ (if ω i then 2 else 4) : ℝ)

lemma viOverflowDispatch_def (ω : Fin 3 → Bool) (i : Fin 3) :
    viOverflowDispatch ω i =
      minVehicles viBenchmarkInstance.vehicleCap
        (ssOrderQty ⟨2, 5⟩ (if ω i then 2 else 4) : ℝ) := rfl

@[simp, grind =] lemma viOverflowDispatch_apply (ω : Fin 3 → Bool) (i : Fin 3) :
    viOverflowDispatch ω i = if ω i then 1 else 0 := by
  have hC : viBenchmarkInstance.vehicleCap = 5.625 := rfl
  rw [viOverflowDispatch_def, hC]
  cases hω : ω i
  · simp [ssOrderQty_def]
  · simp only [↓reduceIte]
    have hqty : ssOrderQty ⟨2, 5⟩ 2 = 3 := rfl
    rw [hqty, minVehicles_def]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

/-- Constructive mean-vs-realization fleet-overflow theorem on `viBenchmarkInstance`: under
independent uniform two-point customer inventory states (`Optimization.uniformWeights`), the
admissible `(s, S)` policy `(2, 5)` has expected total vehicle usage `q_MIP = 3 / 2 < 2 = q`, yet
simultaneous realized vehicle demand strictly exceeds `q = 2` with probability `1 / 8 > 0`. -/
theorem viBenchmark_mean_lt_fleet_yet_positive_overflow :
    let w := Optimization.uniformWeights (Fin 3 → Bool)
    IsAdmissibleSSPair 6 ⟨2, 5⟩ ∧
      Optimization.IsProbWeights w ∧
      (∑ i : Fin 3, ∑ ω : Fin 3 → Bool, w ω * (viOverflowDispatch ω i : ℝ)) = 3 / 2 ∧
      (∑ i : Fin 3, ∑ ω : Fin 3 → Bool, w ω * (viOverflowDispatch ω i : ℝ)) <
        (viBenchmarkInstance.fleetSize : ℝ) ∧
      (∑ ω ∈ Finset.univ.filter
          (fun ω : Fin 3 → Bool ↦
            viBenchmarkInstance.fleetSize < ∑ i : Fin 3, viOverflowDispatch ω i), w ω) = 1 / 8 ∧
      0 < ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin 3 → Bool ↦
            viBenchmarkInstance.fleetSize < ∑ i : Fin 3, viOverflowDispatch ω i), w ω := by
  intro w
  have hadm : IsAdmissibleSSPair 6 ⟨2, 5⟩ := isAdmissibleSSPair_iff.mpr ⟨by decide, by decide⟩
  have hprob : Optimization.IsProbWeights w :=
    Optimization.isProbWeights_uniformWeights (Fin 3 → Bool)
  have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num
  have hfleet : viBenchmarkInstance.fleetSize = 2 := rfl
  have hw : ∀ ω : Fin 3 → Bool, w ω = (8 : ℝ)⁻¹ := fun ω ↦ by
    dsimp only [w]; rw [Optimization.uniformWeights_apply, hcard]
  have hcustMean : ∀ i : Fin 3,
      (∑ ω : Fin 3 → Bool, w ω * (viOverflowDispatch ω i : ℝ)) = 1 / 2 := by
    intro i
    simp only [hw, viOverflowDispatch_apply, ← Finset.mul_sum]
    have hnat : (∑ x : Fin 3 → Bool, if x i = true then (1 : ℕ) else 0) = 4 := by
      fin_cases i <;> decide
    have hcount :
        (∑ x : Fin 3 → Bool, ((if x i = true then (1 : ℕ) else 0 : ℕ) : ℝ)) = 4 := by
      exact_mod_cast hnat
    rw [hcount]; norm_num
  have hmean : (∑ i : Fin 3, ∑ ω : Fin 3 → Bool, w ω * (viOverflowDispatch ω i : ℝ)) = 3 / 2 := by
    simp only [hcustMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hfilter :
      Finset.univ.filter (fun ω : Fin 3 → Bool ↦
        viBenchmarkInstance.fleetSize < ∑ i : Fin 3, viOverflowDispatch ω i) =
        {fun _ ↦ true} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfleet, viOverflowDispatch_apply,
      Finset.mem_singleton]
    constructor
    · intro hgt
      rw [Fin.sum_univ_three] at hgt
      have hle1 : ∀ j : Fin 3, (if ω j = true then 1 else 0) ≤ 1 := fun _ ↦ by split_ifs <;> omega
      have h0 := hle1 0; have h1 := hle1 1; have h2 := hle1 2
      ext i
      by_contra hf
      have hi : ω i = false := Bool.eq_false_iff.mpr hf
      fin_cases i
      · change ω 0 = false at hi; simp only [hi, Bool.false_eq_true, ↓reduceIte] at hgt; omega
      · change ω 1 = false at hi; simp only [hi, Bool.false_eq_true, ↓reduceIte] at hgt; omega
      · change ω 2 = false at hi; simp only [hi, Bool.false_eq_true, ↓reduceIte] at hgt; omega
    · rintro rfl; decide
  have hoverflow : (∑ ω ∈ Finset.univ.filter (fun ω : Fin 3 → Bool ↦
      viBenchmarkInstance.fleetSize < ∑ i : Fin 3, viOverflowDispatch ω i), w ω) = 1 / 8 := by
    rw [hfilter, Finset.sum_singleton, hw]; norm_num
  exact ⟨hadm, hprob, hmean, by rw [hmean, hfleet]; norm_num, hoverflow,
    by rw [hoverflow]; norm_num⟩

/-! ### 4. Power-of-Two (PO2) Single-Customer Cycle Cost and Multiple-Choice MIP -/

/-- Exact recursive expected holding, lost-sales, and terminal replenishment transportation cost
over `m` remaining periods of a cyclic order-up-to-`S` policy starting from current stock `s`. -/
noncomputable def po2CycleExpectedCost {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (S : ℕ) : ℕ → ℝ → ℝ
  | 0, s => transportCost inst i (minVehicles inst.vehicleCap (posPart ((S : ℝ) - s)))
  | m + 1, s => ∑ ω : Ωd, pi ω * (custStochCost inst s (vali ω) +
      po2CycleExpectedCost inst i pi vali S m (posPart (s - vali ω)))

@[simp, grind =] lemma po2CycleExpectedCost_zero {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (S : ℕ) (s : ℝ) :
    po2CycleExpectedCost inst i pi vali S 0 s =
      transportCost inst i (minVehicles inst.vehicleCap (posPart ((S : ℝ) - s))) := rfl
@[simp, grind =] lemma po2CycleExpectedCost_succ {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (S m : ℕ) (s : ℝ) :
    po2CycleExpectedCost inst i pi vali S (m + 1) s =
      ∑ ω : Ωd, pi ω * (custStochCost inst s (vali ω) +
        po2CycleExpectedCost inst i pi vali S m (posPart (s - vali ω))) := rfl

/-- Exact expected per-period total cost `c_i^t(S)` of visiting customer `i` every `t` periods
under order-up-to level `S` (guarded at `0` when `t = 0`). -/
noncomputable def po2CustomerIntervalCost {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (t S : ℕ) : ℝ :=
  if t = 0 then 0 else po2CycleExpectedCost inst i pi vali S t (S : ℝ) / (t : ℝ)

lemma po2CustomerIntervalCost_def {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (t S : ℕ) :
    po2CustomerIntervalCost inst i pi vali t S =
      if t = 0 then 0 else po2CycleExpectedCost inst i pi vali S t (S : ℝ) / (t : ℝ) := rfl
@[simp, grind =] lemma po2CustomerIntervalCost_zero_interval {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (S : ℕ) :
    po2CustomerIntervalCost inst i pi vali 0 S = 0 := by simp [po2CustomerIntervalCost_def]
lemma po2CustomerIntervalCost_of_pos {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (pi : Ωd → ℝ) (vali : Ωd → ℝ) {t : ℕ} (ht : 0 < t)
    (S : ℕ) :
    po2CustomerIntervalCost inst i pi vali t S =
      po2CycleExpectedCost inst i pi vali S t (S : ℝ) / (t : ℝ) := by
  rw [po2CustomerIntervalCost_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne']

/-- Non-negativity of `po2CustomerIntervalCost` on a well-posed DIRP instance under non-negative
scenario probability weights. -/
theorem po2CustomerIntervalCost_nonneg {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst) (i : Fin N)
    {pi : Ωd → ℝ} (hpi : ∀ ω : Ωd, 0 ≤ pi ω) (vali : Ωd → ℝ) (t S : ℕ) :
    0 ≤ po2CustomerIntervalCost inst i pi vali t S := by
  have hcycle : ∀ (m : ℕ) (s : ℝ), 0 ≤ po2CycleExpectedCost inst i pi vali S m s := by
    intro m; induction m with
    | zero => exact fun _ ↦ hw.transportCost_nonneg i _
    | succ m ih =>
      exact fun s ↦ Finset.sum_nonneg fun ω _ ↦
        mul_nonneg (hpi ω) (add_nonneg (hw.custStochCost_nonneg s (vali ω)) (ih _))
  rw [po2CustomerIntervalCost_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (hcycle t (S : ℝ)) (Nat.cast_nonneg t)

/-- At order-up-to level `S = 0` under non-negative demands and probability weights `pi`, zero
replenishments occur and `po2CustomerIntervalCost` equals expected lost sales `ℓ E[φᵢ]` for every
`t > 0`. -/
theorem po2CustomerIntervalCost_zero_orderUpTo {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) {pi : Ωd → ℝ} (hpi : Optimization.IsProbWeights pi)
    {vali : Ωd → ℝ} (hval : ∀ ω : Ωd, 0 ≤ vali ω) {t : ℕ} (ht : 0 < t) :
    po2CustomerIntervalCost inst i pi vali t 0 =
      inst.lostSalePenalty * ∑ ω : Ωd, pi ω * vali ω := by
  have hcycle : ∀ m : ℕ, po2CycleExpectedCost inst i pi vali 0 m 0 =
      (m : ℝ) * (inst.lostSalePenalty * ∑ ω : Ωd, pi ω * vali ω) := by
    intro m; induction m with
    | zero => simp [po2CycleExpectedCost_zero, posPart_zero, minVehicles_zero, transportCost_zero]
    | succ m ih =>
      rw [po2CycleExpectedCost_succ]
      have hterm : ∀ ω : Ωd, custStochCost inst 0 (vali ω) +
          po2CycleExpectedCost inst i pi vali 0 m (posPart (0 - vali ω)) =
          inst.lostSalePenalty * vali ω +
            (m : ℝ) * (inst.lostSalePenalty * ∑ ω' : Ωd, pi ω' * vali ω') := fun ω ↦ by
        have hpos : posPart (0 - vali ω) = 0 := posPart_of_nonpos (by linarith [hval ω])
        have hneg : negPart (0 - vali ω) = vali ω := by
          rw [negPart_of_nonpos (by linarith [hval ω])]; ring
        rw [hpos, ih, custStochCost_def, hpos, hneg]; ring
      simp only [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpi.sum_eq_one, one_mul]
      have hpull : (∑ ω : Ωd, pi ω * (inst.lostSalePenalty * vali ω)) =
          inst.lostSalePenalty * ∑ ω : Ωd, pi ω * vali ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hpull]; push_cast; ring
  rw [po2CustomerIntervalCost_of_pos inst i pi vali ht 0, Nat.cast_zero, hcycle t,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht.ne')]

/-- Best per-period PO2 cycle cost `c_i^t = min_{S ∈ {0, ..., U_i}} c_i^t(S)` for customer `i` and
interval `t`. -/
noncomputable def po2BestIntervalCost {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (Ui : ℕ) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (t : ℕ) : ℝ :=
  (Finset.Iic Ui).inf' Finset.nonempty_Iic (po2CustomerIntervalCost inst i pi vali t)

lemma po2BestIntervalCost_def {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (Ui : ℕ) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (t : ℕ) :
    po2BestIntervalCost inst i Ui pi vali t =
      (Finset.Iic Ui).inf' Finset.nonempty_Iic (po2CustomerIntervalCost inst i pi vali t) := rfl

/-- `po2BestIntervalCost` bounds every integer order-up-to level `S ≤ Ui` from below and is
attained at an optimal integer level `SStar ≤ Ui`. -/
theorem exists_orderUpTo_eq_po2BestIntervalCost {N : ℕ} {Ωd : Type*} [Fintype Ωd]
    (inst : DIRPInstance N) (i : Fin N) (Ui : ℕ) (pi : Ωd → ℝ) (vali : Ωd → ℝ) (t : ℕ) :
    (∀ S : ℕ, S ≤ Ui →
        po2BestIntervalCost inst i Ui pi vali t ≤ po2CustomerIntervalCost inst i pi vali t S) ∧
      ∃ SStar : ℕ, SStar ≤ Ui ∧
        po2CustomerIntervalCost inst i pi vali t SStar =
          po2BestIntervalCost inst i Ui pi vali t := by
  rw [po2BestIntervalCost_def]
  refine ⟨fun S hS ↦ Finset.inf'_le _ (Finset.mem_Iic.mpr hS), ?_⟩
  obtain ⟨SStar, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' Finset.nonempty_Iic (po2CustomerIntervalCost inst i pi vali t)
  exact ⟨SStar, Finset.mem_Iic.mp hmem, heq.symm⟩

/-- Finite exponent set `{0, 1, ..., τ}` indexing power-of-two replenishment intervals. -/
def po2Exponents (τ : ℕ) : Finset ℕ := Finset.range (τ + 1)

lemma po2Exponents_def (τ : ℕ) : po2Exponents τ = Finset.range (τ + 1) := rfl
@[simp, grind =] lemma card_po2Exponents (τ : ℕ) : (po2Exponents τ).card = τ + 1 := by
  rw [po2Exponents_def, Finset.card_range]

/-- Power-of-two candidate replenishment interval set `{1, 2, 4, ..., 2 ^ τ}`. -/
def po2Intervals (τ : ℕ) : Finset ℕ := (Finset.range (τ + 1)).image (2 ^ ·)

lemma po2Intervals_def (τ : ℕ) : po2Intervals τ = (Finset.range (τ + 1)).image (2 ^ ·) := rfl

/-- Exact cardinality `τ + 1` of `po2Intervals τ` by injectivity of `k ↦ 2 ^ k`. -/
@[simp, grind =] theorem card_po2Intervals (τ : ℕ) : (po2Intervals τ).card = τ + 1 := by
  rw [po2Intervals_def, Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)),
    Finset.card_range]

/-- Every power-of-two interval `t ∈ po2Intervals τ` is strictly positive. -/
theorem pos_of_mem_po2Intervals {τ t : ℕ} (ht : t ∈ po2Intervals τ) : 0 < t := by
  rcases Finset.mem_image.mp (po2Intervals_def τ ▸ ht) with ⟨_, _, rfl⟩
  exact Nat.pow_pos (by norm_num)

/-- At the computational benchmark bound `τ = 4`, `po2Intervals 4 = {1, 2, 4, 8, 16}`. -/
theorem po2Intervals_four : po2Intervals 4 = {1, 2, 4, 8, 16} := by
  rw [po2Intervals_def]; decide

/-- Binary feasibility predicate for the PO2 interval-selection MIP over exponents
`k ∈ Fin (τ + 1)` representing visit intervals `t = 2 ^ k`. -/
def IsPO2MIPBinarySolution {N : ℕ} (τ q : ℕ) (z : Fin N → Fin (τ + 1) → ℕ) : Prop :=
  (∀ i : Fin N, ∀ k : Fin (τ + 1), z i k = 0 ∨ z i k = 1) ∧
    (∀ i : Fin N, ∑ k : Fin (τ + 1), z i k = 1) ∧
    (∑ i : Fin N, ∑ k : Fin (τ + 1), (1 / (2 ^ k.val : ℝ)) * (z i k : ℝ) ≤ (q : ℝ))

lemma isPO2MIPBinarySolution_def {N : ℕ} (τ q : ℕ) (z : Fin N → Fin (τ + 1) → ℕ) :
    IsPO2MIPBinarySolution τ q z = ((∀ i : Fin N, ∀ k : Fin (τ + 1), z i k = 0 ∨ z i k = 1) ∧
      (∀ i : Fin N, ∑ k : Fin (τ + 1), z i k = 1) ∧
      (∑ i : Fin N, ∑ k : Fin (τ + 1), (1 / (2 ^ k.val : ℝ)) * (z i k : ℝ) ≤ (q : ℝ))) := rfl
@[simp, grind =] lemma isPO2MIPBinarySolution_iff {N : ℕ} {τ q : ℕ}
    {z : Fin N → Fin (τ + 1) → ℕ} :
    IsPO2MIPBinarySolution τ q z ↔
      IsSSMIPBinarySolution (fun (_ : Fin N) (k : Fin (τ + 1)) ↦ 1 / (2 ^ k.val : ℝ)) (q : ℝ) z :=
  Iff.rfl

/-- Objective value `∑ i, ∑ k, c i k * z i k` of the PO2 interval-selection MIP. -/
noncomputable def po2MIPObj {N τ : ℕ} (c : Fin N → Fin (τ + 1) → ℝ)
    (z : Fin N → Fin (τ + 1) → ℕ) : ℝ := ∑ i : Fin N, ∑ k : Fin (τ + 1), c i k * (z i k : ℝ)

lemma po2MIPObj_def {N τ : ℕ} (c : Fin N → Fin (τ + 1) → ℝ) (z : Fin N → Fin (τ + 1) → ℕ) :
    po2MIPObj c z = ∑ i : Fin N, ∑ k : Fin (τ + 1), c i k * (z i k : ℝ) := rfl
@[simp, grind =] lemma po2MIPObj_eq_ssMIPBinaryObj {N τ : ℕ} (c : Fin N → Fin (τ + 1) → ℝ)
    (z : Fin N → Fin (τ + 1) → ℕ) : po2MIPObj c z = ssMIPBinaryObj c z := rfl

/-- Exact equivalence between PO2 binary MIP solutions and exponent assignments
`κ : Fin N → Fin (τ + 1)` satisfying `∑ i, 1 / 2 ^ (κ i) ≤ q`. -/
noncomputable def po2ExponentEquivBinary {N : ℕ} (τ q : ℕ) :
    {κ : Fin N → Fin (τ + 1) // ∑ i : Fin N, (1 / (2 ^ (κ i).val : ℝ)) ≤ (q : ℝ)} ≃
      {z : Fin N → Fin (τ + 1) → ℕ // IsPO2MIPBinarySolution τ q z} :=
  ssMIPSelectionEquivBinary (fun (_ : Fin N) (k : Fin (τ + 1)) ↦ 1 / (2 ^ k.val : ℝ)) (q : ℝ)

/-- Exact feasibility characterization of the PO2 MIP: a feasible binary schedule selection exists
if and only if `N ≤ q * 2 ^ τ`. -/
theorem exists_isPO2MIPBinarySolution_iff (N τ q : ℕ) :
    (∃ z : Fin N → Fin (τ + 1) → ℕ, IsPO2MIPBinarySolution τ q z) ↔ N ≤ q * 2 ^ τ := by
  simp only [isPO2MIPBinarySolution_iff, exists_isSSMIPBinarySolution_iff]
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (τ + 1) ↦ (1 / (2 ^ k.val : ℝ))) =
        1 / (2 ^ τ : ℝ) := by
    apply le_antisymm
    · have hle := Finset.inf'_le (fun k : Fin (τ + 1) ↦ (1 / (2 ^ k.val : ℝ)))
        (Finset.mem_univ (Fin.last τ))
      rwa [Fin.val_last] at hle
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      have hk : k.val ≤ τ := Nat.lt_succ_iff.mp k.isLt
      have hpow : (2 ^ k.val : ℝ) ≤ (2 ^ τ : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hk
      exact one_div_le_one_div_of_le (by positivity) hpow
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinf]
  rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ τ : ℝ))]
  exact_mod_cast Iff.rfl

/-- Whenever `N ≤ q * 2 ^ τ`, the PO2 MIP objective attains its global minimum. -/
theorem exists_isLeast_po2MIPObj {N τ q : ℕ} (c : Fin N → Fin (τ + 1) → ℝ)
    (hN : N ≤ q * 2 ^ τ) :
    ∃ zStar : Fin N → Fin (τ + 1) → ℕ, IsPO2MIPBinarySolution τ q zStar ∧
      IsLeast (po2MIPObj c '' {z | IsPO2MIPBinarySolution τ q z}) (po2MIPObj c zStar) :=
  exists_isLeast_ssMIPBinaryObj c (fun (_ : Fin N) (k : Fin (τ + 1)) ↦ 1 / (2 ^ k.val : ℝ)) (q : ℝ)
    ((exists_isPO2MIPBinarySolution_iff N τ q).mpr hN)

/-- Concrete feasibility and global minimum attainment of the PO2 MIP at `τ = 4` across all nine
large-scale benchmark grid configurations `(N, q) ∈ {9, 12, 15} × {4, 5, 6}`. -/
theorem po2MIP_feasible_benchmark_grid {N q : ℕ}
    (hN : N ∈ ({9, 12, 15} : Finset ℕ)) (hq : q ∈ ({4, 5, 6} : Finset ℕ))
    (c : Fin N → Fin 5 → ℝ) :
    (∃ z : Fin N → Fin 5 → ℕ, IsPO2MIPBinarySolution 4 q z) ∧
      ∃ zStar : Fin N → Fin 5 → ℕ, IsPO2MIPBinarySolution 4 q zStar ∧
        IsLeast (po2MIPObj c '' {z | IsPO2MIPBinarySolution 4 q z}) (po2MIPObj c zStar) := by
  have hbound : N ≤ q * 2 ^ 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN hq; omega
  exact ⟨(exists_isPO2MIPBinarySolution_iff N 4 q).mpr hbound, exists_isLeast_po2MIPObj c hbound⟩

/-! ### 5. Combinatorial & Number-Theoretic PO2 Cyclic Fleet-Scheduling Theorem -/

/-- Number of customers scheduled for replenishment on period `d` under positive visit intervals
`t` and phase offsets `r`. -/
def dailyVisitCount {N : ℕ} (t r : Fin N → ℕ) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ d % t i = r i % t i)).card

lemma dailyVisitCount_def {N : ℕ} (t r : Fin N → ℕ) (d : ℕ) :
    dailyVisitCount t r d = (Finset.univ.filter (fun i : Fin N ↦ d % t i = r i % t i)).card := rfl

/-- Fleet-capacity feasibility of a cyclic replenishment schedule `(t, r)` under `q` vehicles: at
most `q` customers are visited on every period `d`. -/
def IsCyclicFleetSchedule {N : ℕ} (t : Fin N → ℕ) (q : ℕ) (r : Fin N → ℕ) : Prop :=
  ∀ d : ℕ, dailyVisitCount t r d ≤ q

lemma isCyclicFleetSchedule_def {N : ℕ} (t : Fin N → ℕ) (q : ℕ) (r : Fin N → ℕ) :
    IsCyclicFleetSchedule t q r = (∀ d : ℕ, dailyVisitCount t r d ≤ q) := rfl
@[simp, grind =] lemma isCyclicFleetSchedule_iff {N : ℕ} {t : Fin N → ℕ} {q : ℕ}
    {r : Fin N → ℕ} : IsCyclicFleetSchedule t q r ↔ ∀ d : ℕ, dailyVisitCount t r d ≤ q := Iff.rfl

/-- Periodicity of `dailyVisitCount` with respect to any common multiple `P` of the intervals. -/
theorem dailyVisitCount_add_period {N : ℕ} {t : Fin N → ℕ} (r : Fin N → ℕ) {P : ℕ}
    (hP : ∀ i : Fin N, t i ∣ P) (d : ℕ) :
    dailyVisitCount t r (d + P) = dailyVisitCount t r d := by
  rw [dailyVisitCount_def, dailyVisitCount_def]; congr 1; ext i
  rcases hP i with ⟨m, hm⟩; simp [hm, Nat.add_mul_mod_self_left]

/-- `2 ^ τ`-periodicity of `dailyVisitCount` for power-of-two intervals with exponents `k i ≤ τ`. -/
theorem dailyVisitCount_pow_two_periodic {N : ℕ} {k : Fin N → ℕ} {τ : ℕ}
    (hk : ∀ i : Fin N, k i ≤ τ) (r : Fin N → ℕ) (d : ℕ) :
    dailyVisitCount (fun i ↦ 2 ^ k i) r (d + 2 ^ τ) =
      dailyVisitCount (fun i ↦ 2 ^ k i) r d :=
  dailyVisitCount_add_period r (fun i ↦ Nat.pow_dvd_pow 2 (hk i)) d

private lemma card_filter_mod_eq_mul (p m a : ℕ) (hp : 0 < p) (ha : a < p) :
    ((Finset.range (p * m)).filter (fun d ↦ d % p = a)).card = m := by
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ p * j + a,
    fun j₁ j₂ (h : p * j₁ + a = p * j₂ + a) ↦ Nat.mul_left_cancel hp (Nat.add_right_cancel h)⟩
  have hset : (Finset.range (p * m)).filter (fun d ↦ d % p = a) = (Finset.range m).map emb := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hlt, hmod⟩
      refine ⟨d / p, (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hlt), ?_⟩
      change p * (d / p) + a = d
      have hdiv := Nat.div_add_mod d p
      rw [hmod] at hdiv; exact hdiv
    · rintro ⟨j, hj, rfl⟩
      change p * j + a < p * m ∧ (p * j + a) % p = a
      refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
      have hjle : p * (j + 1) ≤ p * m := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj)
      linarith
  rw [hset, Finset.card_map, Finset.card_range]

/-- Universal reciprocal-interval density necessity: for **any** positive integer visit intervals
`t : Fin N → ℕ`, if a cyclic schedule using at most `q` vehicles per period exists, then
`∑ i, 1 / t i ≤ q`. -/
theorem sum_inv_le_of_isCyclicFleetSchedule {N : ℕ} {t : Fin N → ℕ}
    (ht : ∀ i : Fin N, 0 < t i) {q : ℕ}
    (hsched : ∃ r : Fin N → ℕ, IsCyclicFleetSchedule t q r) :
    ∑ i : Fin N, (1 / (t i : ℝ)) ≤ (q : ℝ) := by
  rcases hsched with ⟨r, hr⟩
  let L : ℕ := ∏ i : Fin N, t i
  have hLpos : 0 < L := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ht i).ne')
  have hdvd : ∀ i : Fin N, t i ∣ L := fun i ↦ Finset.dvd_prod_of_mem t (Finset.mem_univ i)
  have hcount : ∀ i : Fin N,
      ((Finset.range L).filter (fun d ↦ d % t i = r i % t i)).card = L / t i := fun i ↦ by
    have hmul : t i * (L / t i) = L := Nat.mul_div_cancel' (hdvd i)
    conv_lhs => rw [← hmul]
    exact card_filter_mod_eq_mul (t i) (L / t i) (r i % t i) (ht i) (Nat.mod_lt (r i) (ht i))
  have hdouble : (∑ d ∈ Finset.range L, dailyVisitCount t r d) = ∑ i : Fin N, (L / t i) := by
    simp only [dailyVisitCount_def, Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.card_filter, hcount i]
  have hle_nat : ∑ i : Fin N, (L / t i) ≤ L * q := by
    rw [← hdouble]
    exact (Finset.sum_le_sum fun d _ ↦ hr d).trans_eq (by simp)
  have hle_real : (∑ i : Fin N, ((L / t i : ℕ) : ℝ)) ≤ (L : ℝ) * (q : ℝ) := by
    exact_mod_cast hle_nat
  have hterm : ∀ i : Fin N, ((L / t i : ℕ) : ℝ) = (L : ℝ) * (1 / (t i : ℝ)) := fun i ↦ by
    have hmul : (t i : ℝ) * ((L / t i : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    have htne : (t i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ht i).ne'
    rw [← hmul, mul_one_div, mul_comm (t i : ℝ), mul_div_cancel_right₀ _ htne]
  simp only [hterm, ← Finset.mul_sum] at hle_real
  exact le_of_mul_le_mul_left hle_real (Nat.cast_pos.mpr hLpos)

private lemma dyadic_two_bin_partition {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α) (_ : S.card = n) (e : α → ℕ) (M q : ℕ),
      (∀ x ∈ S, e x ≤ M) → (∑ x ∈ S, 2 ^ e x) ≤ 2 * (q * 2 ^ M) →
      ∃ A B : Finset α, A ∪ B = S ∧ Disjoint A B ∧
        (∑ x ∈ A, 2 ^ e x) ≤ q * 2 ^ M ∧ (∑ x ∈ B, 2 ^ e x) ≤ q * 2 ^ M
  | 0, S, hcard, _, _, _, _, _ => by
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨∅, ∅, by simp, Finset.disjoint_empty_left _, by simp, by simp⟩
  | n + 1, S, hcard, e, M, q, he, hsum => by
    obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image e (Finset.card_pos.mp (by omega))
    let S' := S.erase x₀
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hx₀, hcard]; omega
    have he' : ∀ x ∈ S', e x ≤ M := fun x hx ↦ he x (Finset.mem_of_mem_erase hx)
    have hsplit : (2 ^ e x₀) + ∑ x ∈ S', 2 ^ e x = ∑ x ∈ S, 2 ^ e x :=
      Finset.add_sum_erase S (fun x ↦ 2 ^ e x) hx₀
    have hsum' : (∑ x ∈ S', 2 ^ e x) ≤ 2 * (q * 2 ^ M) :=
      (Nat.le_add_left _ _).trans (hsplit.trans_le hsum)
    obtain ⟨A', B', hAB', hdisj', hA', hB'⟩ :=
      dyadic_two_bin_partition n S' hcard' e M q he' hsum'
    have hmemA' : ∀ x ∈ A', x ∈ S' := fun x hx ↦ hAB' ▸ Finset.mem_union_left B' hx
    have hmemB' : ∀ x ∈ B', x ∈ S' := fun x hx ↦ hAB' ▸ Finset.mem_union_right A' hx
    have hx₀A' : x₀ ∉ A' := fun hm ↦ Finset.notMem_erase x₀ S (hmemA' x₀ hm)
    have hx₀B' : x₀ ∉ B' := fun hm ↦ Finset.notMem_erase x₀ S (hmemB' x₀ hm)
    let d := 2 ^ e x₀
    have hd_pos : 0 < d := Nat.pow_pos (by norm_num)
    have hd_A : d ∣ ∑ x ∈ A', 2 ^ e x := Finset.dvd_sum fun x hx ↦
      Nat.pow_dvd_pow 2 (hmin x (Finset.mem_of_mem_erase (hmemA' x hx)))
    have hd_B : d ∣ ∑ x ∈ B', 2 ^ e x := Finset.dvd_sum fun x hx ↦
      Nat.pow_dvd_pow 2 (hmin x (Finset.mem_of_mem_erase (hmemB' x hx)))
    have hd_Q : d ∣ q * 2 ^ M := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (he x₀ hx₀)) q
    have htotal : d + (∑ x ∈ A', 2 ^ e x) + (∑ x ∈ B', 2 ^ e x) ≤ 2 * (q * 2 ^ M) := by
      have hu : ∑ x ∈ S', 2 ^ e x = (∑ x ∈ A', 2 ^ e x) + ∑ x ∈ B', 2 ^ e x := by
        rw [← hAB', Finset.sum_union hdisj']
      dsimp only [d]; linarith
    rcases hd_A with ⟨uA, huA⟩; rcases hd_B with ⟨uB, huB⟩; rcases hd_Q with ⟨uQ, huQ⟩
    rcases le_total uA uB with hle | hle
    · refine ⟨insert x₀ A', B', ?_, Finset.disjoint_insert_left.mpr ⟨hx₀B', hdisj'⟩, ?_, hB'⟩
      · rw [Finset.insert_union, hAB', Finset.insert_erase hx₀]
      · rw [Finset.sum_insert hx₀A']; change d + ∑ x ∈ A', 2 ^ e x ≤ q * 2 ^ M
        have huA_lt : uA < uQ := by
          by_contra hge
          have hge' : uQ ≤ uA := not_lt.mp hge
          have hmulA : d * uQ ≤ d * uA := Nat.mul_le_mul_left d hge'
          have hmulB : d * uQ ≤ d * uB := Nat.mul_le_mul_left d (hge'.trans hle)
          linarith
        have hsucc : d * (uA + 1) ≤ d * uQ := Nat.mul_le_mul_left d (Nat.succ_le_of_lt huA_lt)
        linarith
    · refine ⟨A', insert x₀ B', ?_, Finset.disjoint_insert_right.mpr ⟨hx₀A', hdisj'⟩, hA', ?_⟩
      · rw [Finset.union_insert, hAB', Finset.insert_erase hx₀]
      · rw [Finset.sum_insert hx₀B']; change d + ∑ x ∈ B', 2 ^ e x ≤ q * 2 ^ M
        have huB_lt : uB < uQ := by
          by_contra hge
          have hge' : uQ ≤ uB := not_lt.mp hge
          have hmulB : d * uQ ≤ d * uB := Nat.mul_le_mul_left d hge'
          have hmulA : d * uQ ≤ d * uA := Nat.mul_le_mul_left d (hge'.trans hle)
          linarith
        have hsucc : d * (uB + 1) ≤ d * uQ := Nat.mul_le_mul_left d (Nat.succ_le_of_lt huB_lt)
        linarith

private lemma two_mul_add_one_mod_two_mul (m p : ℕ) (hp : 0 < p) :
    (2 * m + 1) % (2 * p) = 2 * (m % p) + 1 := by
  have hdiv := (Nat.div_add_mod m p).symm
  have hm := Nat.mod_lt m hp
  have hlt : 2 * (m % p) + 1 < 2 * p := by omega
  have heq : 2 * m + 1 = (2 * p) * (m / p) + (2 * (m % p) + 1) := by linarith
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma exists_dyadic_subset_schedule {N : ℕ} :
    ∀ (M : ℕ) (S : Finset (Fin N)) (k : Fin N → ℕ) (q : ℕ),
      (∀ i ∈ S, k i ≤ M) → (∑ i ∈ S, 2 ^ (M - k i)) ≤ q * 2 ^ M →
      ∃ r : Fin N → ℕ, ∀ d : ℕ,
        (S.filter (fun i ↦ d % 2 ^ k i = r i % 2 ^ k i)).card ≤ q
  | 0, S, k, q, _, hsum => by
    refine ⟨fun _ ↦ 0, fun d ↦ (Finset.card_filter_le S _).trans ?_⟩
    have h1 : (∑ i ∈ S, 2 ^ (0 - k i)) = S.card := by simp
    simpa [h1] using hsum
  | M + 1, S, k, q, hk, hsum => by
    let S0 := S.filter (fun i ↦ k i = 0)
    let Spos := S.filter (fun i ↦ k i ≠ 0)
    have hpart : S0 ∪ Spos = S := Finset.filter_union_filter_not_eq (fun i ↦ k i = 0) S
    have hdisj0 : Disjoint S0 Spos := Finset.disjoint_filter_filter_not S S (fun i ↦ k i = 0)
    have hsum0 : (∑ i ∈ S0, 2 ^ (M + 1 - k i)) = S0.card * 2 ^ (M + 1) := by
      have hcongr : ∀ i ∈ S0, 2 ^ (M + 1 - k i) = 2 ^ (M + 1) := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]; simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    let k' : Fin N → ℕ := fun i ↦ k i - 1
    have hk' : ∀ i ∈ Spos, k' i ≤ M := fun i hi ↦ by
      have hki := hk i (Finset.mem_filter.mp hi).1
      dsimp only [k']; omega
    have hsum_pos_eq :
        (∑ i ∈ Spos, 2 ^ (M + 1 - k i)) = ∑ i ∈ Spos, 2 ^ (M - k' i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : k i ≠ 0 := (Finset.mem_filter.mp hi).2
        dsimp only [k']; exact congrArg (2 ^ ·) (by omega)
    have hsplit_sum :
        S0.card * 2 ^ (M + 1) + ∑ i ∈ Spos, 2 ^ (M - k' i) ≤ q * 2 ^ (M + 1) := by
      rw [← hsum0, ← hsum_pos_eq, ← Finset.sum_union hdisj0, hpart]; exact hsum
    have hpow_pos : 0 < 2 ^ (M + 1) := Nat.pow_pos (by norm_num)
    have hS0_le : S0.card ≤ q := by
      by_contra hgt
      have hmul : (q + 1) * 2 ^ (M + 1) ≤ S0.card * 2 ^ (M + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (not_le.mp hgt))
      rw [Nat.succ_mul] at hmul; omega
    let q' := q - S0.card
    have hqeq : S0.card + q' = q := Nat.add_sub_of_le hS0_le
    have hsum_pos_le : (∑ i ∈ Spos, 2 ^ (M - k' i)) ≤ 2 * (q' * 2 ^ M) := by
      have hpow2 : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
      nlinarith
    obtain ⟨A, B, hAB, hdisjAB, hA_sum, hB_sum⟩ :=
      dyadic_two_bin_partition Spos.card Spos rfl (fun i ↦ M - k' i) M q'
        (fun i _ ↦ Nat.sub_le M (k' i)) hsum_pos_le
    obtain ⟨rA, hrA⟩ := exists_dyadic_subset_schedule M A k' q'
      (fun i hi ↦ hk' i (hAB ▸ Finset.mem_union_left B hi)) hA_sum
    obtain ⟨rB, hrB⟩ := exists_dyadic_subset_schedule M B k' q'
      (fun i hi ↦ hk' i (hAB ▸ Finset.mem_union_right A hi)) hB_sum
    let r : Fin N → ℕ := fun i ↦
      if i ∈ A then 2 * rA i else if i ∈ B then 2 * rB i + 1 else 0
    refine ⟨r, fun d ↦ ?_⟩
    let P : Fin N → Prop := fun i ↦ d % 2 ^ k i = r i % 2 ^ k i
    change (S.filter P).card ≤ q
    have hcard_split :
        (S.filter P).card ≤ S0.card + (A.filter P).card + (B.filter P).card := by
      have hS_decomp : S = S0 ∪ (A ∪ B) := by rw [hAB, hpart]
      rw [hS_decomp, Finset.filter_union, Finset.filter_union]
      calc
        (S0.filter P ∪ (A.filter P ∪ B.filter P)).card ≤
            (S0.filter P).card + (A.filter P ∪ B.filter P).card := Finset.card_union_le _ _
        _ ≤ S0.card + ((A.filter P).card + (B.filter P).card) :=
            Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_union_le _ _)
        _ = S0.card + (A.filter P).card + (B.filter P).card := by omega
    have hk_pow : ∀ i ∈ Spos, 2 ^ k i = 2 * 2 ^ k' i := fun i hi ↦ by
      have hne : k i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hkeq : k i = k' i + 1 := by dsimp only [k']; omega
      rw [hkeq, Nat.pow_succ]; ring
    let m := d / 2
    have hd_cases : d = 2 * m ∨ d = 2 * m + 1 := by
      have hdiv := Nat.div_add_mod d 2; omega
    rcases hd_cases with hdeven | hdodd
    · have hA_le : (A.filter P).card ≤ q' := by
        refine (Finset.card_le_card fun i hi ↦ ?_).trans (hrA m)
        rcases Finset.mem_filter.mp hi with ⟨hiA, hP⟩
        refine Finset.mem_filter.mpr ⟨hiA, ?_⟩
        have hiPos : i ∈ Spos := hAB ▸ Finset.mem_union_left B hiA
        have hr_eq : r i = 2 * rA i := by simp [r, hiA]
        change d % 2 ^ k i = r i % 2 ^ k i at hP
        rw [hdeven, hr_eq, hk_pow i hiPos, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hP
        omega
      have hB_zero : (B.filter P).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiB, hP⟩
        have hiNotA : i ∉ A := Finset.disjoint_right.mp hdisjAB hiB
        have hiPos : i ∈ Spos := hAB ▸ Finset.mem_union_right A hiB
        have hr_eq : r i = 2 * rB i + 1 := by simp [r, hiNotA, hiB]
        change d % 2 ^ k i = r i % 2 ^ k i at hP
        rw [hdeven, hr_eq, hk_pow i hiPos, Nat.mul_mod_mul_left,
          two_mul_add_one_mod_two_mul (rB i) (2 ^ k' i) (Nat.pow_pos (by norm_num))] at hP
        omega
      omega
    · have hA_zero : (A.filter P).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiA, hP⟩
        have hiPos : i ∈ Spos := hAB ▸ Finset.mem_union_left B hiA
        have hr_eq : r i = 2 * rA i := by simp [r, hiA]
        change d % 2 ^ k i = r i % 2 ^ k i at hP
        rw [hdodd, hr_eq, hk_pow i hiPos, Nat.mul_mod_mul_left,
          two_mul_add_one_mod_two_mul m (2 ^ k' i) (Nat.pow_pos (by norm_num))] at hP
        omega
      have hB_le : (B.filter P).card ≤ q' := by
        refine (Finset.card_le_card fun i hi ↦ ?_).trans (hrB m)
        rcases Finset.mem_filter.mp hi with ⟨hiB, hP⟩
        refine Finset.mem_filter.mpr ⟨hiB, ?_⟩
        have hiNotA : i ∉ A := Finset.disjoint_right.mp hdisjAB hiB
        have hiPos : i ∈ Spos := hAB ▸ Finset.mem_union_right A hiB
        have hr_eq : r i = 2 * rB i + 1 := by simp [r, hiNotA, hiB]
        change d % 2 ^ k i = r i % 2 ^ k i at hP
        rw [hdodd, hr_eq, hk_pow i hiPos,
          two_mul_add_one_mod_two_mul m (2 ^ k' i) (Nat.pow_pos (by norm_num)),
          two_mul_add_one_mod_two_mul (rB i) (2 ^ k' i) (Nat.pow_pos (by norm_num))] at hP
        omega
      omega

/-- Exact Power-of-Two Cyclic Fleet-Scheduling Theorem: for **any** exponent assignment
`k : Fin N → ℕ` and **any** vehicle fleet size `q : ℕ`, a `q`-vehicle cyclic replenishment schedule
with visit intervals `2 ^ k i` exists if and only if `∑ i, 1 / 2 ^ k i ≤ q`. -/
theorem exists_isCyclicFleetSchedule_pow_two_iff {N : ℕ} (k : Fin N → ℕ) (q : ℕ) :
    (∃ r : Fin N → ℕ, IsCyclicFleetSchedule (fun i ↦ 2 ^ k i) q r) ↔
      ∑ i : Fin N, (1 / (2 ^ k i : ℝ)) ≤ (q : ℝ) := by
  constructor
  · intro h
    simpa [Nat.cast_pow] using
      sum_inv_le_of_isCyclicFleetSchedule (t := fun i ↦ 2 ^ k i)
        (fun _ ↦ Nat.pow_pos (by norm_num)) h
  · intro hsum
    let M : ℕ := Finset.univ.sup k
    have hk : ∀ i : Fin N, k i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
    have hmul_real : (∑ i : Fin N, (2 ^ (M - k i) : ℝ)) ≤ (q : ℝ) * (2 ^ M : ℝ) := by
      have hterm : ∀ i : Fin N, (2 ^ (M - k i) : ℝ) = (2 ^ M : ℝ) * (1 / (2 ^ k i : ℝ)) :=
        fun i ↦ by
          have hM : M = (M - k i) + k i := (Nat.sub_add_cancel (hk i)).symm
          have hpow : (2 ^ M : ℝ) = (2 ^ (M - k i) : ℝ) * (2 ^ k i : ℝ) := by
            conv_lhs => rw [hM]
            rw [pow_add]
          rw [hpow, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]
      simp only [hterm, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _)
    have hmul_nat : (∑ i ∈ Finset.univ, 2 ^ (M - k i)) ≤ q * 2 ^ M := by exact_mod_cast hmul_real
    obtain ⟨r, hr⟩ := exists_dyadic_subset_schedule M Finset.univ k q (fun i _ ↦ hk i) hmul_nat
    exact ⟨r, hr⟩

/-- Every feasible binary solution `z` of the PO2 MIP induces a valid `2 ^ τ`-periodic `q`-vehicle
cyclic replenishment schedule with intervals in `po2Intervals τ` and matching MIP objective. -/
theorem exists_cyclicFleetSchedule_of_isPO2MIPBinarySolution {N τ q : ℕ}
    {z : Fin N → Fin (τ + 1) → ℕ} (hz : IsPO2MIPBinarySolution τ q z)
    (c : Fin N → Fin (τ + 1) → ℝ) :
    ∃ (κ : Fin N → Fin (τ + 1)) (r : Fin N → ℕ),
      z = indicatorOfSelection κ ∧
        (∀ i : Fin N, 2 ^ (κ i).val ∈ po2Intervals τ) ∧
        po2MIPObj c z = ∑ i : Fin N, c i (κ i) ∧
        IsCyclicFleetSchedule (fun i ↦ 2 ^ (κ i).val) q r ∧
        ∀ d : ℕ, dailyVisitCount (fun i ↦ 2 ^ (κ i).val) r (d + 2 ^ τ) =
          dailyVisitCount (fun i ↦ 2 ^ (κ i).val) r d := by
  rw [isPO2MIPBinarySolution_iff] at hz
  rcases exists_selection_of_isSSMIPBinarySolution hz c with ⟨κ, hzeq, hκ_sel, hobj⟩
  obtain ⟨r, hr⟩ := (exists_isCyclicFleetSchedule_pow_two_iff (fun i ↦ (κ i).val) q).mpr
    (isSSMIPSelection_iff.mp hκ_sel)
  refine ⟨κ, r, hzeq, fun i ↦ ?_, hobj, hr,
    dailyVisitCount_pow_two_periodic (fun i ↦ Nat.lt_succ_iff.mp (κ i).isLt) r⟩
  rw [po2Intervals_def, Finset.mem_image]
  exact ⟨(κ i).val, Finset.mem_range.mpr (κ i).isLt, rfl⟩

/-! ### 6. Coprime Visit Collisions and the Non-PO2 Counterexample `{1, 2, 3}` -/

/-- Chinese Remainder Theorem coprime visit collision lemma: if distinct customers `i ≠ j` have
positive coprime visit intervals `t i` and `t j`, then for **every** phase vector `r` and **every**
window `[d0, d0 + t i * t j)`, there exists a period `d` in that window on which both `i` and `j`
require replenishment simultaneously (`2 ≤ dailyVisitCount t r d`). -/
theorem exists_simultaneous_visit_of_coprime {N : ℕ} {t : Fin N → ℕ} {i j : Fin N}
    (hne : i ≠ j) (hti : 0 < t i) (htj : 0 < t j) (hcop : Nat.Coprime (t i) (t j))
    (r : Fin N → ℕ) (d0 : ℕ) :
    ∃ d ∈ Finset.Ico d0 (d0 + t i * t j),
      d % t i = r i % t i ∧ d % t j = r j % t j ∧ 2 ≤ dailyVisitCount t r d := by
  let P := t i * t j
  have hP : 0 < P := Nat.mul_pos hti htj
  let crt := Nat.chineseRemainder hcop (r i) (r j)
  let x := crt.val
  have hx_lt : x < P := Nat.chineseRemainder_lt_mul hcop (r i) (r j) hti.ne' htj.ne'
  have hxi : x % t i = r i % t i := crt.property.1
  have hxj : x % t j = r j % t j := crt.property.2
  let q0 := d0 / P
  let rem := d0 % P
  have hd0_eq : P * q0 + rem = d0 := Nat.div_add_mod d0 P
  have hrem_lt : rem < P := Nat.mod_lt d0 hP
  let d := if rem ≤ x then P * q0 + x else P * (q0 + 1) + x
  have hd_mem : d ∈ Finset.Ico d0 (d0 + P) := by
    rw [Finset.mem_Ico]; dsimp only [d]; split_ifs
    · omega
    · have hmul : P * (q0 + 1) = P * q0 + P := by ring
      omega
  have hd_form : ∃ m : ℕ, d = P * m + x := by
    dsimp only [d]; split_ifs
    · exact ⟨q0, rfl⟩
    · exact ⟨q0 + 1, rfl⟩
  rcases hd_form with ⟨m, hm⟩
  have hdi : d % t i = r i % t i := by
    have hPi : P * m + x = t i * (t j * m) + x := by dsimp [P]; ring
    rw [hm, hPi, Nat.mul_add_mod, hxi]
  have hdj : d % t j = r j % t j := by
    have hPj : P * m + x = t j * (t i * m) + x := by dsimp [P]; ring
    rw [hm, hPj, Nat.mul_add_mod, hxj]
  have htwo : 2 ≤ dailyVisitCount t r d := by
    rw [dailyVisitCount_def, ← Finset.card_pair hne]
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with rfl | rfl
    · exact hdi
    · exact hdj
  exact ⟨d, hd_mem, hdi, hdj, htwo⟩

/-- Non-PO2 candidate interval set `{1, 2, 3, 5}`. -/
def nonPO2CandidateSet : Finset ℕ := {1, 2, 3, 5}
lemma nonPO2CandidateSet_def : nonPO2CandidateSet = {1, 2, 3, 5} := rfl

/-- Three-customer non-PO2 visit interval assignment `![1, 2, 3]` drawn from `{1, 2, 3, 5}`. -/
def nonPO2Intervals : Fin 3 → ℕ := ![1, 2, 3]
lemma nonPO2Intervals_def : nonPO2Intervals = ![1, 2, 3] := rfl

/-- Every interval in `nonPO2Intervals` belongs to `nonPO2CandidateSet = {1, 2, 3, 5}`. -/
theorem nonPO2Intervals_mem_candidateSet (i : Fin 3) :
    nonPO2Intervals i ∈ nonPO2CandidateSet := by fin_cases i <;> decide

/-- Exact reciprocal-interval sum `1 + 1/2 + 1/3 = 11/6` of `nonPO2Intervals`. -/
theorem sum_inv_nonPO2Intervals :
    (∑ i : Fin 3, (1 / (nonPO2Intervals i : ℝ))) = 11 / 6 := by
  rw [Fin.sum_univ_three, nonPO2Intervals_def]; norm_num

/-- Non-PO2 counterexample theorem for `nonPO2Intervals = ![1, 2, 3]` and fleet size `q = 2`:
(1) the reciprocal-density bound `∑ i, 1 / t i = 11 / 6 ≤ 2` is satisfied;
(2) for **every** phase vector `r : Fin 3 → ℕ` and **every** 6-period block `[6m, 6m + 6)`, there
exists a period `d` on which all `3` customers require simultaneous replenishment; and
(3) consequently, no `2`-vehicle cyclic replenishment schedule exists. -/
theorem nonPO2_counterexample_one_two_three :
    (∑ i : Fin 3, (1 / (nonPO2Intervals i : ℝ))) = 11 / 6 ∧
      (∑ i : Fin 3, (1 / (nonPO2Intervals i : ℝ))) ≤ (2 : ℝ) ∧
      (∀ (r : Fin 3 → ℕ) (m : ℕ),
        ∃ d ∈ Finset.Ico (6 * m) (6 * m + 6), dailyVisitCount nonPO2Intervals r d = 3) ∧
      ¬ ∃ r : Fin 3 → ℕ, IsCyclicFleetSchedule nonPO2Intervals 2 r := by
  have hsum := sum_inv_nonPO2Intervals
  have hle : (∑ i : Fin 3, (1 / (nonPO2Intervals i : ℝ))) ≤ (2 : ℝ) := by rw [hsum]; norm_num
  have hblock : ∀ (r : Fin 3 → ℕ) (m : ℕ),
      ∃ d ∈ Finset.Ico (6 * m) (6 * m + 6), dailyVisitCount nonPO2Intervals r d = 3 := by
    intro r m
    have hcop : Nat.Coprime (nonPO2Intervals 1) (nonPO2Intervals 2) := by decide
    obtain ⟨d, hd_mem, hd1, hd2, _⟩ :=
      exists_simultaneous_visit_of_coprime (i := (1 : Fin 3)) (j := (2 : Fin 3))
        (by decide) (by decide) (by decide) hcop r (6 * m)
    have hprod : nonPO2Intervals 1 * nonPO2Intervals 2 = 6 := rfl
    rw [hprod] at hd_mem
    refine ⟨d, hd_mem, ?_⟩
    rw [dailyVisitCount_def]
    have hall : Finset.univ.filter
        (fun i : Fin 3 ↦ d % nonPO2Intervals i = r i % nonPO2Intervals i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i
      · change d % 1 = r 0 % 1; omega
      · exact hd1
      · exact hd2
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hnosched : ¬ ∃ r : Fin 3 → ℕ, IsCyclicFleetSchedule nonPO2Intervals 2 r := by
    rintro ⟨r, hr⟩
    obtain ⟨d, _, hd3⟩ := hblock r 0
    have hle2 := hr d
    omega
  exact ⟨hsum, hle, hblock, hnosched⟩

end Papers.arxiv_2503_05276
