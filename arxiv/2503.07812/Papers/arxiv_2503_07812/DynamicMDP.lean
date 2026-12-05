module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Lienkamp, Mike Hewitt, Axel
   Parmentier, Maximilian Schiffer, "Operational route planning under uncertainty for Demand
   Adaptive Systems", arXiv:2503.07812, https://arxiv.org/abs/2503.07812. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07812.Defs
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic and Stochastic MDP Formulation for Demand Adaptive Systems

Formalization of Section 3.2 (Dynamic and stochastic problem setting) of Lienkamp, Hewitt,
Parmentier, and Schiffer, *Operational route planning under uncertainty for Demand Adaptive
Systems* (`arXiv:2503.07812`), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_07812.IsFeasibleReqSet`, `Papers.arxiv_2503_07812.IsAdmissibleAction`,
  `Papers.arxiv_2503_07812.stagePayoff`, `Papers.arxiv_2503_07812.nextAccepted`,
  `Papers.arxiv_2503_07812.terminalPayoff`, `Papers.arxiv_2503_07812.terminalValue`,
  `Papers.arxiv_2503_07812.terminalValueReal`:
  Feasible accepted request sets, accept/reject action spaces, stage rewards, terminal route
  payoff, and terminal value function (Equation 3).
- `Papers.arxiv_2503_07812.exists_terminal_optimal`:
  Attainment of the terminal routing optimum whenever the accepted request set is feasible.
- `Papers.arxiv_2503_07812.bellmanValueReal`, `Papers.arxiv_2503_07812.greedyBellmanPolicy`,
  `Papers.arxiv_2503_07812.policyPathProfit`, `Papers.arxiv_2503_07812.policyExpectedValue`:
  Finite-horizon Bellman recursion (Equations 2–3), greedy optimal policy, sample-path profit,
  and expected policy value.
- `Papers.arxiv_2503_07812.admissible_preserves_feasible` and
  `Papers.arxiv_2503_07812.policy_terminal_feasible`:
  Invariance of feasibility across accept/reject decisions, ensuring terminal route feasibility.
- `Papers.arxiv_2503_07812.policyExpectedValue_le_bellmanValue` and
  `Papers.arxiv_2503_07812.greedyBellmanPolicy_achieves`:
  Finite-horizon Bellman optimality over admissible deterministic policies.
- `Papers.arxiv_2503_07812.terminal_plus_utility_le_fullInfo`,
  `Papers.arxiv_2503_07812.policyPathProfit_le_fullInfoOptVal`,
  `Papers.arxiv_2503_07812.bellmanValue_le_expected_fullInfo`, and
  `Papers.arxiv_2503_07812.fullInfo_upper_bound_from_empty`:
  Pathwise and expected full-information upper bounds via the offline MILP (Problem 1).
-/

namespace Papers.arxiv_2503_07812

open scoped BigOperators

public section

/-! ### 1. Feasible request sets, action spaces, and terminal routing value -/

section ActionAndTerminal

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*}

/-- A finite set `S` of accepted requests is feasible if there exists a feasible DAS route
`(x, t)` serving every request in `S`. -/
def IsFeasibleReqSet (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) : Prop :=
  ∃ x t, RouteServesSet N req S x t

lemma isFeasibleReqSet_def (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) :
    IsFeasibleReqSet N req S = ∃ x t, RouteServesSet N req S x t := by rfl

lemma isFeasibleReqSet_iff (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) :
    IsFeasibleReqSet N req S ↔ ∃ x t, RouteServesSet N req S x t := by exact Iff.rfl

/-- Any subset of a feasible accepted request set is feasible. -/
theorem IsFeasibleReqSet.mono {N : DASNetwork V n} {req : R → DASRequest N} {S₁ S₂ : Finset R}
    (hsub : S₁ ⊆ S₂) (hS₂ : IsFeasibleReqSet N req S₂) : IsFeasibleReqSet N req S₁ := by
  rcases hS₂ with ⟨x, t, hserv⟩
  rw [routeServesSet_iff] at hserv
  exact ⟨x, t, (routeServesSet_iff N req S₁ x t).mpr ⟨hserv.1, fun r hr => hserv.2 r (hsub hr)⟩⟩

/-- Feasibility of the empty accepted request set is equivalent to existence of a feasible route. -/
theorem isFeasibleReqSet_empty_iff (N : DASNetwork V n) (req : R → DASRequest N) :
    IsFeasibleReqSet N req ∅ ↔ ∃ x t, RouteFeasible N x t := by
  constructor
  · rintro ⟨x, t, hserv⟩
    exact ⟨x, t, ((routeServesSet_iff N req ∅ x t).mp hserv).1⟩
  · rintro ⟨x, t, hroute⟩
    exact ⟨x, t, (routeServesSet_iff N req ∅ x t).mpr
      ⟨hroute, fun _ hr => (Finset.notMem_empty _ hr).elim⟩⟩

/-- Updated set of accepted requests after taking action `a` (`true` = accept, `false` = reject)
on arriving request `r`. -/
def nextAccepted [DecidableEq R] (S : Finset R) (r : R) (a : Bool) : Finset R :=
  if a then insert r S else S

lemma nextAccepted_def [DecidableEq R] (S : Finset R) (r : R) (a : Bool) :
    nextAccepted S r a = if a then insert r S else S := by rfl

@[simp] lemma nextAccepted_false [DecidableEq R] (S : Finset R) (r : R) :
    nextAccepted S r false = S := by rfl

@[simp] lemma nextAccepted_true [DecidableEq R] (S : Finset R) (r : R) :
    nextAccepted S r true = insert r S := by rfl

/-- Previously accepted requests remain accepted after any action. -/
lemma subset_nextAccepted [DecidableEq R] (S : Finset R) (r : R) (a : Bool) :
    S ⊆ nextAccepted S r a := by
  cases a
  · exact Finset.Subset.refl S
  · exact Finset.subset_insert r S

/-- The updated accepted set is always a subset of `insert r S`. -/
lemma nextAccepted_subset_insert [DecidableEq R] (S : Finset R) (r : R) (a : Bool) :
    nextAccepted S r a ⊆ insert r S := by
  cases a
  · exact Finset.subset_insert r S
  · exact Finset.Subset.refl (insert r S)

/-- Admissibility of action `a : Bool` at accepted set `S` and new request `r`: rejecting
(`a = false`) is always admissible, while accepting (`a = true`) is admissible if and only if
there exists a feasible route serving `insert r S`. -/
def IsAdmissibleAction [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r : R) (a : Bool) : Prop :=
  match a with
  | false => True
  | true => IsFeasibleReqSet N req (insert r S)

lemma isAdmissibleAction_def [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r : R) (a : Bool) :
    IsAdmissibleAction N req S r a =
      match a with
      | false => True
      | true => IsFeasibleReqSet N req (insert r S) := by rfl

@[simp] lemma isAdmissibleAction_false [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r : R) :
    IsAdmissibleAction N req S r false := by exact trivial

@[simp] lemma isAdmissibleAction_true_iff [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r : R) :
    IsAdmissibleAction N req S r true ↔ IsFeasibleReqSet N req (insert r S) := by exact Iff.rfl

/-- Taking any admissible action from a feasible accepted request set preserves feasibility. -/
theorem admissible_preserves_feasible [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r : R} {a : Bool}
    (hS : IsFeasibleReqSet N req S) (ha : IsAdmissibleAction N req S r a) :
    IsFeasibleReqSet N req (nextAccepted S r a) := by
  cases a with
  | false => exact hS
  | true => exact ha

/-- Stage reward `R(χ_θ, a)`: accepting request `r` yields utility `u(r)` and rejecting yields
`0`. -/
def stagePayoff (N : DASNetwork V n) (req : R → DASRequest N) (r : R) (a : Bool) : ℝ :=
  if a then (req r).utility else 0

lemma stagePayoff_def (N : DASNetwork V n) (req : R → DASRequest N) (r : R) (a : Bool) :
    stagePayoff N req r a = if a then (req r).utility else 0 := by rfl

@[simp] lemma stagePayoff_false (N : DASNetwork V n) (req : R → DASRequest N) (r : R) :
    stagePayoff N req r false = 0 := by rfl

@[simp] lemma stagePayoff_true (N : DASNetwork V n) (req : R → DASRequest N) (r : R) :
    stagePayoff N req r true = (req r).utility := by rfl

/-- Stage payoffs are always nonnegative. -/
lemma stagePayoff_nonneg (N : DASNetwork V n) (req : R → DASRequest N) (r : R) (a : Bool) :
    0 ≤ stagePayoff N req r a := by
  cases a
  · simp
  · exact le_of_lt (req r).utility_pos

/-- Terminal route payoff `R_T(x) = -∑_{(i,j) ∈ A} c_{ij} x_{ij}` (negative route cost). -/
noncomputable def terminalPayoff (N : DASNetwork V n) (x : V → V → ℝ) : ℝ :=
  -routeCost N x

lemma terminalPayoff_def (N : DASNetwork V n) (x : V → V → ℝ) :
    terminalPayoff N x = -routeCost N x := by rfl

@[simp] lemma terminalPayoff_apply (N : DASNetwork V n) (x : V → V → ℝ) :
    terminalPayoff N x = -routeCost N x := by rfl

/-- Every feasible route has nonpositive terminal payoff (since arc costs are positive and binary
arc variables are nonnegative). -/
theorem terminalPayoff_nonpos {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) : terminalPayoff N x ≤ 0 := by
  rw [terminalPayoff_apply, neg_nonpos, routeCost_def]
  refine Finset.sum_nonneg fun e he => ?_
  have hadj : N.graph.Adj e.1 e.2 := (N.mem_arcs_iff e).mp he
  exact mul_nonneg (le_of_lt (N.graph_cost_pos hadj)) (hx.nonneg hadj)

/-- The set of terminal payoffs achieved by routes serving all requests in `S`. -/
def terminalPayoffValues (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) : Set ℝ :=
  { v : ℝ | ∃ x t, RouteServesSet N req S x t ∧ terminalPayoff N x = v }

lemma mem_terminalPayoffValues_iff (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (v : ℝ) :
    v ∈ terminalPayoffValues N req S ↔
      ∃ x t, RouteServesSet N req S x t ∧ terminalPayoff N x = v := by
  exact Iff.rfl

private lemma terminalPayoffValues_eq_objectiveValues (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) :
    terminalPayoffValues N req S =
      objectiveValues N req (∅ : Finset R) (fun x _ t => RouteServesSet N req S x t) := by
  ext v
  simp only [mem_terminalPayoffValues_iff, mem_objectiveValues_iff, fullInfoObjective_def,
    Finset.sum_empty, zero_sub, terminalPayoff_apply]
  exact ⟨fun ⟨x, t, h, hv⟩ => ⟨x, fun _ => 0, t, h, hv⟩,
    fun ⟨x, _, t, h, hv⟩ => ⟨x, t, h, hv⟩⟩

/-- The set of achievable terminal payoffs over routes serving `S` is finite. -/
theorem finite_terminalPayoffValues (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) : (terminalPayoffValues N req S).Finite := by
  rw [terminalPayoffValues_eq_objectiveValues]
  refine finite_objectiveValues fun x y t h => ?_
  have hroute : RouteFeasible N x t := ((routeServesSet_iff N req S x t).mp h).1
  refine ⟨((routeFeasible_iff N x t).mp hroute).1, ?_⟩
  rw [isBinaryReqVar_iff]
  intro _ hr
  exact (Finset.notMem_empty _ hr).elim

/-- Real-valued terminal value `sup { -routeCost N x | ∃ t, RouteServesSet N req S x t }`
(meaningful whenever `IsFeasibleReqSet N req S`). -/
noncomputable def terminalValueReal (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) : ℝ :=
  sSup (terminalPayoffValues N req S)

lemma terminalValueReal_def (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) :
    terminalValueReal N req S = sSup (terminalPayoffValues N req S) := by rfl

/-- Optimal terminal value `V_T(S)` in `WithBot ℝ` (`⊥` if `S` is infeasible, and the finite
optimal terminal payoff otherwise). -/
noncomputable def terminalValue (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) : WithBot ℝ :=
  @ite (WithBot ℝ) (IsFeasibleReqSet N req S) (Classical.propDecidable _)
    (terminalValueReal N req S : WithBot ℝ) ⊥

/-- `terminalValue` equals `⊥` if and only if `S` is infeasible. -/
theorem terminalValue_eq_bot_iff (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R) :
    terminalValue N req S = ⊥ ↔ ¬ IsFeasibleReqSet N req S := by
  classical
  unfold terminalValue
  split_ifs with h
  · simp only [WithBot.coe_ne_bot, h, not_true_eq_false]
  · simp only [h, not_false_eq_true]

/-- When `S` is feasible, `terminalValue N req S` coerces from `terminalValueReal N req S`. -/
theorem terminalValue_eq_coe {N : DASNetwork V n} {req : R → DASRequest N} {S : Finset R}
    (hS : IsFeasibleReqSet N req S) :
    terminalValue N req S = (terminalValueReal N req S : WithBot ℝ) := by
  classical
  unfold terminalValue
  simp only [hS, ↓reduceIte]

/-- Every route serving `S` has terminal payoff at most `terminalValueReal N req S`. -/
theorem terminalPayoff_le_terminalValueReal {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {x : V → V → ℝ} {t : Fin (n + 1) → ℝ} (h : RouteServesSet N req S x t) :
    terminalPayoff N x ≤ terminalValueReal N req S := by
  rw [terminalValueReal_def]
  exact le_csSup (finite_terminalPayoffValues N req S).bddAbove ⟨x, t, h, rfl⟩

/-- Every route serving `S` has terminal payoff at most `terminalValue N req S`. -/
theorem terminalPayoff_le_terminalValue {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {x : V → V → ℝ} {t : Fin (n + 1) → ℝ} (h : RouteServesSet N req S x t) :
    (terminalPayoff N x : WithBot ℝ) ≤ terminalValue N req S := by
  rw [terminalValue_eq_coe ⟨x, t, h⟩]
  exact WithBot.coe_le_coe.mpr (terminalPayoff_le_terminalValueReal h)

/-- Existence of an optimal terminal route whenever `IsFeasibleReqSet N req S`. -/
theorem exists_terminal_optimal {N : DASNetwork V n} {req : R → DASRequest N} {S : Finset R}
    (hS : IsFeasibleReqSet N req S) :
    ∃ x t, RouteServesSet N req S x t ∧
      terminalValue N req S = (terminalPayoff N x : WithBot ℝ) ∧
      terminalValueReal N req S = terminalPayoff N x ∧
      ∀ x' t', RouteServesSet N req S x' t' → terminalPayoff N x' ≤ terminalPayoff N x := by
  classical
  have hfin : (terminalPayoffValues N req S).Finite := finite_terminalPayoffValues N req S
  have hne : (terminalPayoffValues N req S).Nonempty := by
    rcases hS with ⟨x, t, h⟩
    exact ⟨terminalPayoff N x, x, t, h, rfl⟩
  let Sfin : Finset ℝ := hfin.toFinset
  have hSne : Sfin.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hcoe : (Sfin : Set ℝ) = terminalPayoffValues N req S := hfin.coe_toFinset
  have hsSup : sSup (terminalPayoffValues N req S) = Sfin.max' hSne :=
    le_antisymm
      (csSup_le hne fun v hv => Finset.le_max' Sfin v (Finset.mem_coe.mp (hcoe.symm ▸ hv)))
      (le_csSup hfin.bddAbove (hcoe ▸ Finset.mem_coe.mpr (Finset.max'_mem Sfin hSne)))
  have hmem : sSup (terminalPayoffValues N req S) ∈ terminalPayoffValues N req S := by
    rw [hsSup, ← hcoe]
    exact Finset.mem_coe.mpr (Finset.max'_mem Sfin hSne)
  rcases hmem with ⟨x, t, hserv, hval⟩
  have hreal : terminalValueReal N req S = terminalPayoff N x := by
    rw [terminalValueReal_def, hval]
  refine ⟨x, t, hserv, ?_, hreal, ?_⟩
  · rw [terminalValue_eq_coe hS, hreal]
  · intro x' t' hserv'
    rw [← hreal]
    exact terminalPayoff_le_terminalValueReal hserv'

/-- Serving a larger feasible set of requests cannot increase the terminal routing value. -/
theorem terminalValueReal_antitone {N : DASNetwork V n} {req : R → DASRequest N}
    {S₁ S₂ : Finset R} (hsub : S₁ ⊆ S₂) (hS₂ : IsFeasibleReqSet N req S₂) :
    terminalValueReal N req S₂ ≤ terminalValueReal N req S₁ := by
  obtain ⟨x, t, hserv, _, hval, _⟩ := exists_terminal_optimal hS₂
  rw [hval]
  have hserv' := (routeServesSet_iff N req S₂ x t).mp hserv
  exact terminalPayoff_le_terminalValueReal
    ((routeServesSet_iff N req S₁ x t).mpr ⟨hserv'.1, fun r hr => hserv'.2 r (hsub hr)⟩)

/-- For any feasible request set `S`, the optimal terminal routing value is nonpositive. -/
theorem terminalValueReal_nonpos {N : DASNetwork V n} {req : R → DASRequest N} {S : Finset R}
    (hS : IsFeasibleReqSet N req S) : terminalValueReal N req S ≤ 0 := by
  obtain ⟨x, t, hserv, _, hval, _⟩ := exists_terminal_optimal hS
  rw [hval]
  have hroute : RouteFeasible N x t := ((routeServesSet_iff N req S x t).mp hserv).1
  exact terminalPayoff_nonpos ((routeFeasible_iff N x t).mp hroute).1

end ActionAndTerminal

/-! ### 2. Finite-horizon Bellman recursion, policies, and sample paths -/

section BellmanAndPolicies

variable {V : Type*} [Fintype V] {n : ℕ} {R Ω : Type*}

/-- Maximum of `f : Bool → ℝ` over admissible actions `a ∈ A(S, r)`. -/
noncomputable def maxAdmissible [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r : R) (f : Bool → ℝ) : ℝ :=
  @ite ℝ (IsAdmissibleAction N req S r true) (Classical.propDecidable _)
    (max (f false) (f true)) (f false)

/-- Greedy admissible action attaining `maxAdmissible N req S r f`. -/
noncomputable def argmaxAdmissible [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r : R) (f : Bool → ℝ) : Bool :=
  @ite Bool (IsAdmissibleAction N req S r true ∧ f false < f true)
    (Classical.propDecidable _) true false

private lemma le_maxAdmissible [DecidableEq R] {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r : R} {f : Bool → ℝ} {a : Bool}
    (ha : IsAdmissibleAction N req S r a) :
    f a ≤ maxAdmissible N req S r f := by
  classical
  unfold maxAdmissible
  cases a with
  | false =>
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  | true =>
    simp only [ha, ↓reduceIte]
    exact le_max_right _ _

private lemma isAdmissibleAction_argmaxAdmissible [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r : R) (f : Bool → ℝ) :
    IsAdmissibleAction N req S r (argmaxAdmissible N req S r f) := by
  classical
  unfold argmaxAdmissible
  split_ifs with h
  · exact h.1
  · exact trivial

private lemma apply_argmaxAdmissible [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r : R) (f : Bool → ℝ) :
    f (argmaxAdmissible N req S r f) = maxAdmissible N req S r f := by
  classical
  unfold argmaxAdmissible maxAdmissible
  by_cases hA : IsAdmissibleAction N req S r true
  · by_cases hlt : f false < f true
    · simp only [hA, hlt, and_self, ↓reduceIte, max_eq_right (le_of_lt hlt)]
    · have hle : f true ≤ f false := not_lt.mp hlt
      simp only [hA, hlt, and_false, ↓reduceIte, max_eq_left hle]
  · simp only [hA, false_and, ↓reduceIte]

/-- Finite-horizon Bellman value function `V_k(S, r)` indexed by `k : ℕ` remaining stochastic
request arrivals after the current request `r`. At `k = 0`, the accept/reject decision transitions
directly to terminal routing `terminalValueReal`. -/
noncomputable def bellmanValueReal [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) :
    ℕ → Finset R → R → ℝ
  | 0, S, r =>
      maxAdmissible N req S r fun a =>
        stagePayoff N req r a + terminalValueReal N req (nextAccepted S r a)
  | k + 1, S, r =>
      maxAdmissible N req S r fun a =>
        stagePayoff N req r a +
          ∑ ω : Ω, w k ω * bellmanValueReal N req w arr k (nextAccepted S r a) (arr k ω)

/-- One-step Bellman action value `Q_k(S, r, a)` for choosing action `a` at `(k, S, r)`. -/
noncomputable def bellmanActionValue [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) :
    ℕ → Finset R → R → Bool → ℝ
  | 0, S, r, a =>
      stagePayoff N req r a + terminalValueReal N req (nextAccepted S r a)
  | k + 1, S, r, a =>
      stagePayoff N req r a +
        ∑ ω : Ω, w k ω * bellmanValueReal N req w arr k (nextAccepted S r a) (arr k ω)

@[simp] lemma bellmanActionValue_zero [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) (S : Finset R) (r : R)
    (a : Bool) :
    bellmanActionValue N req w arr 0 S r a =
      stagePayoff N req r a + terminalValueReal N req (nextAccepted S r a) := by rfl

@[simp] lemma bellmanActionValue_succ [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) (k : ℕ) (S : Finset R) (r : R)
    (a : Bool) :
    bellmanActionValue N req w arr (k + 1) S r a =
      stagePayoff N req r a +
        ∑ ω : Ω, w k ω * bellmanValueReal N req w arr k (nextAccepted S r a) (arr k ω) := by rfl

@[simp] lemma bellmanValueReal_zero [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) (S : Finset R) (r : R) :
    bellmanValueReal N req w arr 0 S r =
      maxAdmissible N req S r (bellmanActionValue N req w arr 0 S r) := by rfl

@[simp] lemma bellmanValueReal_succ [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) (k : ℕ) (S : Finset R) (r : R) :
    bellmanValueReal N req w arr (k + 1) S r =
      maxAdmissible N req S r (bellmanActionValue N req w arr (k + 1) S r) := by rfl

lemma bellmanValueReal_eq_maxAdmissible [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) (k : ℕ) (S : Finset R) (r : R) :
    bellmanValueReal N req w arr k S r =
      maxAdmissible N req S r (bellmanActionValue N req w arr k S r) := by
  cases k <;> rfl

/-- A deterministic policy `π : ℕ → Finset R → R → Bool` is admissible if it selects an
admissible action `π k S r ∈ A(S, r)` at every remaining-horizon index `k`, accepted set `S`,
and arriving request `r`. -/
def IsAdmissiblePolicy [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (π : ℕ → Finset R → R → Bool) : Prop :=
  ∀ (k : ℕ) (S : Finset R) (r : R), IsAdmissibleAction N req S r (π k S r)

lemma isAdmissiblePolicy_def [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (π : ℕ → Finset R → R → Bool) :
    IsAdmissiblePolicy N req π =
      ∀ (k : ℕ) (S : Finset R) (r : R), IsAdmissibleAction N req S r (π k S r) := by rfl

@[simp] lemma isAdmissiblePolicy_iff [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (π : ℕ → Finset R → R → Bool) :
    IsAdmissiblePolicy N req π ↔
      ∀ (k : ℕ) (S : Finset R) (r : R), IsAdmissibleAction N req S r (π k S r) := by exact Iff.rfl

/-- Greedy policy maximizing the one-step Bellman action value over admissible actions. -/
noncomputable def greedyBellmanPolicy [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) :
    ℕ → Finset R → R → Bool :=
  fun k S r => argmaxAdmissible N req S r (bellmanActionValue N req w arr k S r)

/-- The greedy Bellman policy is admissible at every state. -/
theorem greedyBellmanPolicy_isAdmissible [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) :
    IsAdmissiblePolicy N req (greedyBellmanPolicy N req w arr) := by
  intro k S r
  exact isAdmissibleAction_argmaxAdmissible N req S r (bellmanActionValue N req w arr k S r)

/-- Terminal set `S_T` of accepted requests obtained by following policy `π` from `(S, r)` along a
sample path `path : Fin k → Ω` of `k` subsequent arrival outcomes. -/
def policyTerminalSet [DecidableEq R] (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ), Finset R → R → (Fin k → Ω) → Finset R
  | 0, S, r, _ => nextAccepted S r (π 0 S r)
  | k + 1, S, r, path =>
      policyTerminalSet arr π k (nextAccepted S r (π (k + 1) S r)) (arr k (path 0))
        (fun i => path i.succ)

@[simp] lemma policyTerminalSet_zero [DecidableEq R] (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) (S : Finset R) (r : R) (path : Fin 0 → Ω) :
    policyTerminalSet arr π 0 S r path = nextAccepted S r (π 0 S r) := by rfl

@[simp] lemma policyTerminalSet_succ [DecidableEq R] (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) (k : ℕ) (S : Finset R) (r : R) (path : Fin (k + 1) → Ω) :
    policyTerminalSet arr π (k + 1) S r path =
      policyTerminalSet arr π k (nextAccepted S r (π (k + 1) S r)) (arr k (path 0))
        (fun i => path i.succ) := by rfl

/-- Following any admissible policy from a feasible request set `S` along any sample path yields
a feasible terminal request set `S_T` (ensuring feasibility at decision time `T`). -/
theorem policy_terminal_feasible [DecidableEq R] {N : DASNetwork V n} {req : R → DASRequest N}
    {arr : ℕ → Ω → R} {π : ℕ → Finset R → R → Bool} (hπ : IsAdmissiblePolicy N req π) :
    ∀ (k : ℕ) {S : Finset R} (r : R) (path : Fin k → Ω),
      IsFeasibleReqSet N req S → IsFeasibleReqSet N req (policyTerminalSet arr π k S r path)
  | 0, _, r, _, hS => admissible_preserves_feasible hS (hπ 0 _ r)
  | k + 1, _, r, path, hS =>
      policy_terminal_feasible hπ k (arr k (path 0)) (fun i => path i.succ)
        (admissible_preserves_feasible hS (hπ (k + 1) _ r))

/-- Starting from `S = ∅` on a network admitting a feasible route, any admissible policy yields a
feasible terminal request set along every sample path. -/
theorem policy_terminal_feasible_of_empty [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {arr : ℕ → Ω → R} {π : ℕ → Finset R → R → Bool}
    (hπ : IsAdmissiblePolicy N req π) (hroute : ∃ x t, RouteFeasible N x t)
    (k : ℕ) (r : R) (path : Fin k → Ω) :
    IsFeasibleReqSet N req (policyTerminalSet arr π k ∅ r path) :=
  policy_terminal_feasible hπ k r path ((isFeasibleReqSet_empty_iff N req).mpr hroute)

/-- Cumulative stage utility earned by policy `π` from `(S, r)` along sample path `path`. -/
def policyPathPayoffs [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ), Finset R → R → (Fin k → Ω) → ℝ
  | 0, S, r, _ => stagePayoff N req r (π 0 S r)
  | k + 1, S, r, path =>
      stagePayoff N req r (π (k + 1) S r) +
        policyPathPayoffs N req arr π k (nextAccepted S r (π (k + 1) S r)) (arr k (path 0))
          (fun i => path i.succ)

/-- Realized total profit (cumulative stage utility plus optimal terminal route payoff) of policy
`π` from `(S, r)` along sample path `path`. -/
noncomputable def policyPathProfit [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ), Finset R → R → (Fin k → Ω) → ℝ
  | 0, S, r, _ =>
      stagePayoff N req r (π 0 S r) + terminalValueReal N req (nextAccepted S r (π 0 S r))
  | k + 1, S, r, path =>
      stagePayoff N req r (π (k + 1) S r) +
        policyPathProfit N req arr π k (nextAccepted S r (π (k + 1) S r)) (arr k (path 0))
          (fun i => path i.succ)

@[simp] lemma policyPathProfit_zero [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) (S : Finset R) (r : R) (path : Fin 0 → Ω) :
    policyPathProfit N req arr π 0 S r path =
      stagePayoff N req r (π 0 S r) + terminalValueReal N req (nextAccepted S r (π 0 S r)) := by
  rfl

@[simp] lemma policyPathProfit_succ [DecidableEq R] (N : DASNetwork V n) (req : R → DASRequest N)
    (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) (k : ℕ) (S : Finset R) (r : R)
    (path : Fin (k + 1) → Ω) :
    policyPathProfit N req arr π (k + 1) S r path =
      stagePayoff N req r (π (k + 1) S r) +
        policyPathProfit N req arr π k (nextAccepted S r (π (k + 1) S r)) (arr k (path 0))
          (fun i => path i.succ) := by rfl

/-- Decomposition of realized pathwise profit into cumulative stage rewards plus terminal routing
value. -/
theorem policyPathProfit_eq_payoffs_add_terminal [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (arr : ℕ → Ω → R) (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ) (S : Finset R) (r : R) (path : Fin k → Ω),
      policyPathProfit N req arr π k S r path =
        policyPathPayoffs N req arr π k S r path +
          terminalValueReal N req (policyTerminalSet arr π k S r path)
  | 0, _, _, _ => by rfl
  | k + 1, S, r, path => by
      simp only [policyPathProfit, policyPathPayoffs, policyTerminalSet]
      rw [policyPathProfit_eq_payoffs_add_terminal N req arr π k
        (nextAccepted S r (π (k + 1) S r)) (arr k (path 0)) (fun i => path i.succ), add_assoc]

/-- Expected profit of policy `π` starting from `(S, r)` with `k` subsequent arrival stages. -/
noncomputable def policyExpectedValue [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) : ℕ → Finset R → R → ℝ
  | 0, S, r =>
      stagePayoff N req r (π 0 S r) + terminalValueReal N req (nextAccepted S r (π 0 S r))
  | k + 1, S, r =>
      stagePayoff N req r (π (k + 1) S r) +
        ∑ ω : Ω, w k ω *
          policyExpectedValue N req w arr π k (nextAccepted S r (π (k + 1) S r)) (arr k ω)

@[simp] lemma policyExpectedValue_zero [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) (S : Finset R) (r : R) :
    policyExpectedValue N req w arr π 0 S r =
      stagePayoff N req r (π 0 S r) + terminalValueReal N req (nextAccepted S r (π 0 S r)) := by
  rfl

@[simp] lemma policyExpectedValue_succ [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) (k : ℕ) (S : Finset R) (r : R) :
    policyExpectedValue N req w arr π (k + 1) S r =
      stagePayoff N req r (π (k + 1) S r) +
        ∑ ω : Ω, w k ω *
          policyExpectedValue N req w arr π k (nextAccepted S r (π (k + 1) S r)) (arr k ω) := by
  rfl

/-- Bellman optimality upper bound: every admissible policy has expected profit at most the
Bellman value function. -/
theorem policyExpectedValue_le_bellmanValue [Fintype Ω] [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {w : ℕ → Ω → ℝ} {arr : ℕ → Ω → R}
    {π : ℕ → Finset R → R → Bool}
    (hw : ∀ m, Optimization.IsProbWeights (w m)) (hπ : IsAdmissiblePolicy N req π) :
    ∀ (k : ℕ) (S : Finset R) (r : R),
      policyExpectedValue N req w arr π k S r ≤ bellmanValueReal N req w arr k S r
  | 0, S, r => by
      rw [policyExpectedValue_zero, bellmanValueReal_zero, ← bellmanActionValue_zero N req w arr]
      exact le_maxAdmissible (hπ 0 S r)
  | k + 1, S, r => by
      rw [policyExpectedValue_succ, bellmanValueReal_succ]
      have hstep :
          stagePayoff N req r (π (k + 1) S r) +
            ∑ ω : Ω, w k ω *
              policyExpectedValue N req w arr π k (nextAccepted S r (π (k + 1) S r)) (arr k ω) ≤
          bellmanActionValue N req w arr (k + 1) S r (π (k + 1) S r) := by
        rw [bellmanActionValue_succ]
        refine add_le_add le_rfl (Finset.sum_le_sum fun ω _ => ?_)
        exact mul_le_mul_of_nonneg_left
          (policyExpectedValue_le_bellmanValue hw hπ k _ _) ((hw k).nonneg ω)
      exact hstep.trans (le_maxAdmissible (hπ (k + 1) S r))

/-- Attainment of the Bellman optimum: the greedy Bellman policy achieves `bellmanValueReal`
exactly. -/
theorem greedyBellmanPolicy_achieves [Fintype Ω] [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (w : ℕ → Ω → ℝ) (arr : ℕ → Ω → R) :
    ∀ (k : ℕ) (S : Finset R) (r : R),
      policyExpectedValue N req w arr (greedyBellmanPolicy N req w arr) k S r =
        bellmanValueReal N req w arr k S r
  | 0, S, r => by
      rw [policyExpectedValue_zero, bellmanValueReal_zero, ← bellmanActionValue_zero N req w arr]
      exact apply_argmaxAdmissible N req S r (bellmanActionValue N req w arr 0 S r)
  | k + 1, S, r => by
      rw [policyExpectedValue_succ, bellmanValueReal_succ]
      have hcongr :
          ∑ ω : Ω, w k ω *
            policyExpectedValue N req w arr (greedyBellmanPolicy N req w arr) k
              (nextAccepted S r (greedyBellmanPolicy N req w arr (k + 1) S r)) (arr k ω) =
          ∑ ω : Ω, w k ω *
            bellmanValueReal N req w arr k
              (nextAccepted S r (greedyBellmanPolicy N req w arr (k + 1) S r)) (arr k ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [greedyBellmanPolicy_achieves N req w arr k]
      rw [hcongr, ← bellmanActionValue_succ N req w arr]
      exact apply_argmaxAdmissible N req S r (bellmanActionValue N req w arr (k + 1) S r)

/-- Product probability weight of a sample path `path : Fin k → Ω`. -/
def pathProb (w : ℕ → Ω → ℝ) : ∀ (k : ℕ), (Fin k → Ω) → ℝ
  | 0, _ => 1
  | k + 1, path => w k (path 0) * pathProb w k (fun i => path i.succ)

@[simp] lemma pathProb_zero (w : ℕ → Ω → ℝ) (path : Fin 0 → Ω) :
    pathProb w 0 path = 1 := by rfl

@[simp] lemma pathProb_succ (w : ℕ → Ω → ℝ) (k : ℕ) (path : Fin (k + 1) → Ω) :
    pathProb w (k + 1) path = w k (path 0) * pathProb w k (fun i => path i.succ) := by rfl

private lemma sum_fin_succ_pi [Fintype Ω] {k : ℕ} (f : (Fin (k + 1) → Ω) → ℝ) :
    ∑ path : Fin (k + 1) → Ω, f path =
      ∑ ω : Ω, ∑ tail : Fin k → Ω, f (Fin.cons ω tail) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Ω)) _ _ ?_).symm
  intro p
  rfl

/-- Product path weights form probability weights on `Fin k → Ω` whenever each stage weight
satisfies `Optimization.IsProbWeights`. -/
theorem isProbWeights_pathProb [Fintype Ω] {w : ℕ → Ω → ℝ}
    (hw : ∀ m, Optimization.IsProbWeights (w m)) :
    ∀ k : ℕ, Optimization.IsProbWeights (pathProb w k)
  | 0 => by
      refine ⟨fun _ => by simp, ?_⟩
      rw [Fintype.sum_unique]
      rfl
  | k + 1 => by
      have ih := isProbWeights_pathProb hw k
      refine ⟨fun path => mul_nonneg ((hw k).nonneg (path 0)) (ih.nonneg _), ?_⟩
      rw [sum_fin_succ_pi]
      have hinner : ∀ ω : Ω,
          ∑ tail : Fin k → Ω, pathProb w (k + 1) (Fin.cons ω tail) = w k ω := by
        intro ω
        simp only [pathProb_succ, Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.mul_sum, ih.sum_eq_one, mul_one]
      simp_rw [hinner]
      exact (hw k).sum_eq_one

/-- Recursive expected policy profit equals the path-probability weighted expectation of realized
sample-path profits. -/
theorem policyExpectedValue_eq_sum_pathProfit [Fintype Ω] [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {w : ℕ → Ω → ℝ} {arr : ℕ → Ω → R}
    (π : ℕ → Finset R → R → Bool) (hw : ∀ m, Optimization.IsProbWeights (w m)) :
    ∀ (k : ℕ) (S : Finset R) (r : R),
      policyExpectedValue N req w arr π k S r =
        ∑ path : Fin k → Ω, pathProb w k path * policyPathProfit N req arr π k S r path
  | 0, S, r => by
      rw [Fintype.sum_unique, pathProb_zero, one_mul]
      rfl
  | k + 1, S, r => by
      rw [sum_fin_succ_pi, policyExpectedValue_succ]
      have ih_prob := isProbWeights_pathProb hw k
      have hinner : ∀ ω : Ω,
          ∑ tail : Fin k → Ω,
            pathProb w (k + 1) (Fin.cons ω tail) *
              policyPathProfit N req arr π (k + 1) S r (Fin.cons ω tail) =
          w k ω * stagePayoff N req r (π (k + 1) S r) +
            w k ω * policyExpectedValue N req w arr π k
              (nextAccepted S r (π (k + 1) S r)) (arr k ω) := by
        intro ω
        simp only [pathProb_succ, policyPathProfit_succ, Fin.cons_zero, Fin.cons_succ]
        have hmul : ∀ tail : Fin k → Ω,
            w k ω * pathProb w k tail *
              (stagePayoff N req r (π (k + 1) S r) +
                policyPathProfit N req arr π k (nextAccepted S r (π (k + 1) S r))
                  (arr k ω) tail) =
            w k ω * (pathProb w k tail * stagePayoff N req r (π (k + 1) S r)) +
              w k ω * (pathProb w k tail *
                policyPathProfit N req arr π k (nextAccepted S r (π (k + 1) S r))
                  (arr k ω) tail) := fun tail => by ring
        simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ih_prob.sum_eq_one, one_mul, ← policyExpectedValue_eq_sum_pathProfit π hw k]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, (hw k).sum_eq_one, one_mul]

end BellmanAndPolicies

/-! ### 3. Full-information upper bound (Section 3.2) -/

section FullInfoUpperBound

variable {V : Type*} [Fintype V] {n : ℕ} {R Ω : Type*}

/-- Real-valued optimal profit of the full-information MILP, extracted from `fullInfoOptVal` via
`WithBot.unbotD 0`. -/
noncomputable def fullInfoOptValReal (N : DASNetwork V n) (req : R → DASRequest N)
    (reqs : Finset R) : ℝ :=
  (fullInfoOptVal N req reqs).unbotD 0

lemma fullInfoOptValReal_def (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R) :
    fullInfoOptValReal N req reqs = (fullInfoOptVal N req reqs).unbotD 0 := by rfl

/-- Whenever the full-information MILP is feasible, `fullInfoOptVal` coerces from
`fullInfoOptValReal`. -/
theorem fullInfoOptVal_eq_coe {N : DASNetwork V n} {req : R → DASRequest N} {reqs : Finset R}
    (hfeas : ∃ x y t, FullInfoFeasible N req reqs x y t) :
    fullInfoOptVal N req reqs = (fullInfoOptValReal N req reqs : WithBot ℝ) := by
  obtain ⟨x, y, t, _, hval, _⟩ := exists_fullInfo_optimal hfeas
  rw [fullInfoOptValReal_def, hval]
  rfl

private lemma fullInfoFeasible_bin {N : DASNetwork V n} {req : R → DASRequest N}
    {reqs : Finset R} (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ)
    (hf : FullInfoFeasible N req reqs x y t) :
    IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y := by
  rw [fullInfoFeasible_iff] at hf
  exact ⟨((routeFeasible_iff N x t).mp hf.1).1, hf.2.1⟩

/-- Every feasible solution of the full-information MILP has objective at most
`fullInfoOptValReal`. -/
theorem fullInfoObjective_le_fullInfoOptValReal {N : DASNetwork V n} {req : R → DASRequest N}
    {reqs : Finset R} {x : V → V → ℝ} {y : R → ℝ} {t : Fin (n + 1) → ℝ}
    (h : FullInfoFeasible N req reqs x y t) :
    fullInfoObjective N req reqs x y ≤ fullInfoOptValReal N req reqs := by
  have hle : (fullInfoObjective N req reqs x y : WithBot ℝ) ≤ fullInfoOptVal N req reqs := by
    rw [fullInfoOptVal_def]
    exact fullInfoObjective_le_optValWithBot fullInfoFeasible_bin h
  rw [fullInfoOptVal_eq_coe ⟨x, y, t, h⟩] at hle
  exact WithBot.coe_le_coe.mp hle

/-- Any route `(x, t)` serving a subset `S ⊆ reqs` induces a feasible solution of the
full-information MILP over `reqs` with objective `(∑ r ∈ S, u(r)) - routeCost N x`. -/
theorem exists_fullInfoFeasible_of_routeServesSet {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {x : V → V → ℝ} {t : Fin (n + 1) → ℝ}
    (hsub : S ⊆ reqs) (hserv : RouteServesSet N req S x t) :
    ∃ y : R → ℝ, FullInfoFeasible N req reqs x y t ∧
      fullInfoObjective N req reqs x y = (∑ r ∈ S, (req r).utility) - routeCost N x := by
  classical
  have hserv' := (routeServesSet_iff N req S x t).mp hserv
  have hbin : IsBinaryArcVar N x := ((routeFeasible_iff N x t).mp hserv'.1).1
  let y : R → ℝ := fun r => if r ∈ S then 1 else 0
  refine ⟨y, ?_, ?_⟩
  · rw [fullInfoFeasible_iff, isBinaryReqVar_iff, requestService_iff]
    refine ⟨hserv'.1, ?_, ?_⟩
    · intro r _
      dsimp only [y]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro r _
      dsimp only [y]
      split_ifs with hr
      · exact hserv'.2 r hr
      · exact ⟨originFlow_nonneg hbin, destFlow_nonneg hbin⟩
  · rw [fullInfoObjective_def]
    congr 1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp [y, hr]
    · intro r _ hr
      simp [y, hr]

/-- For any subset `S ⊆ reqs` and route `(x, t)` serving `S`, the total utility of `S` minus
the route cost is bounded above by the full-information optimum `fullInfoOptVal N req reqs`. -/
theorem terminal_plus_utility_le_fullInfo {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {x : V → V → ℝ} {t : Fin (n + 1) → ℝ}
    (hsub : S ⊆ reqs) (hserv : RouteServesSet N req S x t) :
    (((∑ r ∈ S, (req r).utility) - routeCost N x : ℝ) : WithBot ℝ) ≤
      fullInfoOptVal N req reqs := by
  obtain ⟨y, hfeas, hobj⟩ := exists_fullInfoFeasible_of_routeServesSet hsub hserv
  rw [← hobj, fullInfoOptVal_def]
  exact fullInfoObjective_le_optValWithBot fullInfoFeasible_bin hfeas

/-- Real-valued version of `terminal_plus_utility_le_fullInfo`. -/
theorem terminal_plus_utility_le_fullInfoReal {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {x : V → V → ℝ} {t : Fin (n + 1) → ℝ}
    (hsub : S ⊆ reqs) (hserv : RouteServesSet N req S x t) :
    (∑ r ∈ S, (req r).utility) - routeCost N x ≤ fullInfoOptValReal N req reqs := by
  obtain ⟨y, hfeas, hobj⟩ := exists_fullInfoFeasible_of_routeServesSet hsub hserv
  rw [← hobj]
  exact fullInfoObjective_le_fullInfoOptValReal hfeas

/-- The finite set of all requests arriving from the current request `r` along a sample path
`path : Fin k → Ω`. -/
def pathRequests [DecidableEq R] (arr : ℕ → Ω → R) :
    ∀ (k : ℕ), R → (Fin k → Ω) → Finset R
  | 0, r, _ => {r}
  | k + 1, r, path => insert r (pathRequests arr k (arr k (path 0)) (fun i => path i.succ))

@[simp] lemma pathRequests_zero [DecidableEq R] (arr : ℕ → Ω → R) (r : R) (path : Fin 0 → Ω) :
    pathRequests arr 0 r path = {r} := by rfl

@[simp] lemma pathRequests_succ [DecidableEq R] (arr : ℕ → Ω → R) (k : ℕ) (r : R)
    (path : Fin (k + 1) → Ω) :
    pathRequests arr (k + 1) r path =
      insert r (pathRequests arr k (arr k (path 0)) (fun i => path i.succ)) := by rfl

/-- Distinctness predicate along a sample path: every arriving request is distinct from all
subsequent arrivals on the path. -/
def PathNodup [DecidableEq R] (arr : ℕ → Ω → R) :
    ∀ (k : ℕ), R → (Fin k → Ω) → Prop
  | 0, _, _ => True
  | k + 1, r, path =>
      r ∉ pathRequests arr k (arr k (path 0)) (fun i => path i.succ) ∧
        PathNodup arr k (arr k (path 0)) (fun i => path i.succ)

@[simp] lemma pathNodup_zero [DecidableEq R] (arr : ℕ → Ω → R) (r : R) (path : Fin 0 → Ω) :
    PathNodup arr 0 r path := by exact trivial

@[simp] lemma pathNodup_succ_iff [DecidableEq R] (arr : ℕ → Ω → R) (k : ℕ) (r : R)
    (path : Fin (k + 1) → Ω) :
    PathNodup arr (k + 1) r path ↔
      r ∉ pathRequests arr k (arr k (path 0)) (fun i => path i.succ) ∧
        PathNodup arr k (arr k (path 0)) (fun i => path i.succ) := by exact Iff.rfl

private lemma policyTerminalSet_subset_union_pathRequests [DecidableEq R] (arr : ℕ → Ω → R)
    (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ) (S : Finset R) (r : R) (path : Fin k → Ω),
      policyTerminalSet arr π k S r path ⊆ S ∪ pathRequests arr k r path
  | 0, S, r, _ => by
      simp only [policyTerminalSet_zero, pathRequests_zero]
      intro q hq
      have h := nextAccepted_subset_insert S r (π 0 S r) hq
      rw [Finset.mem_insert] at h
      rw [Finset.mem_union, Finset.mem_singleton]
      exact h.symm
  | k + 1, S, r, path => by
      simp only [policyTerminalSet_succ, pathRequests_succ]
      have ih := policyTerminalSet_subset_union_pathRequests arr π k
        (nextAccepted S r (π (k + 1) S r)) (arr k (path 0)) (fun i => path i.succ)
      intro q hq
      have h1 := ih hq
      rw [Finset.mem_union] at h1
      rw [Finset.mem_union, Finset.mem_insert]
      rcases h1 with h1 | h1
      · have h2 := nextAccepted_subset_insert S r (π (k + 1) S r) h1
        rw [Finset.mem_insert] at h2
        rcases h2 with rfl | hS
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hS
      · exact Or.inr (Or.inr h1)

private lemma sum_utility_nextAccepted [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r : R} (hr : r ∉ S) (a : Bool) :
    ∑ q ∈ nextAccepted S r a, (req q).utility =
      (∑ q ∈ S, (req q).utility) + stagePayoff N req r a := by
  cases a with
  | false => simp
  | true =>
    simp only [nextAccepted_true, stagePayoff_true, Finset.sum_insert hr]
    ring

private lemma utility_add_policyPathPayoffs_eq_sum_terminal [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {arr : ℕ → Ω → R} (π : ℕ → Finset R → R → Bool) :
    ∀ (k : ℕ) (S : Finset R) (r : R) (path : Fin k → Ω),
      Disjoint S (pathRequests arr k r path) →
      PathNodup arr k r path →
      (∑ q ∈ S, (req q).utility) + policyPathPayoffs N req arr π k S r path =
        ∑ q ∈ policyTerminalSet arr π k S r path, (req q).utility
  | 0, S, r, _, hdisj, _ => by
      have hr : r ∉ S := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_singleton_self r)
      simp only [policyPathPayoffs, policyTerminalSet_zero]
      exact (sum_utility_nextAccepted hr (π 0 S r)).symm
  | k + 1, S, r, path, hdisj, hnodup => by
      rcases hnodup with ⟨hr_not_tail, hnodup_tail⟩
      have hr : r ∉ S := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self r _)
      have hdisj_next :
          Disjoint (nextAccepted S r (π (k + 1) S r))
            (pathRequests arr k (arr k (path 0)) (fun i => path i.succ)) := by
        rw [Finset.disjoint_left]
        intro q hq hq_tail
        have hq' := nextAccepted_subset_insert S r (π (k + 1) S r) hq
        rw [Finset.mem_insert] at hq'
        rcases hq' with rfl | hqS
        · exact hr_not_tail hq_tail
        · exact Finset.disjoint_left.mp hdisj hqS (Finset.mem_insert_of_mem hq_tail)
      simp only [policyPathPayoffs, policyTerminalSet_succ]
      rw [← add_assoc, ← sum_utility_nextAccepted hr (π (k + 1) S r)]
      exact utility_add_policyPathPayoffs_eq_sum_terminal π k
        (nextAccepted S r (π (k + 1) S r)) (arr k (path 0)) (fun i => path i.succ)
        hdisj_next hnodup_tail

/-- Pathwise full-information upper bound starting from an arbitrary feasible accepted set `S`:
the utility already accumulated in `S` plus the policy's realized path profit is bounded above
by `fullInfoOptVal` over `S ∪ pathRequests`. -/
theorem policyPathProfit_add_utility_le_fullInfoOptVal [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {arr : ℕ → Ω → R} {π : ℕ → Finset R → R → Bool}
    (hπ : IsAdmissiblePolicy N req π) {k : ℕ} {S : Finset R} {r : R} {path : Fin k → Ω}
    (hS : IsFeasibleReqSet N req S) (hdisj : Disjoint S (pathRequests arr k r path))
    (hnodup : PathNodup arr k r path) :
    (((∑ q ∈ S, (req q).utility) + policyPathProfit N req arr π k S r path : ℝ) : WithBot ℝ) ≤
      fullInfoOptVal N req (S ∪ pathRequests arr k r path) := by
  have hfeasT : IsFeasibleReqSet N req (policyTerminalSet arr π k S r path) :=
    policy_terminal_feasible hπ k r path hS
  obtain ⟨x, t, hserv, _, hterm, _⟩ := exists_terminal_optimal hfeasT
  have hprofit :
      (∑ q ∈ S, (req q).utility) + policyPathProfit N req arr π k S r path =
        (∑ q ∈ policyTerminalSet arr π k S r path, (req q).utility) - routeCost N x := by
    rw [policyPathProfit_eq_payoffs_add_terminal, ← add_assoc,
      utility_add_policyPathPayoffs_eq_sum_terminal π k S r path hdisj hnodup,
      hterm, terminalPayoff_apply, sub_eq_add_neg]
  rw [hprofit]
  exact terminal_plus_utility_le_fullInfo
    (policyTerminalSet_subset_union_pathRequests arr π k S r path) hserv

/-- Real-valued version of `policyPathProfit_add_utility_le_fullInfoOptVal`. -/
theorem policyPathProfit_add_utility_le_fullInfoOptValReal [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {arr : ℕ → Ω → R} {π : ℕ → Finset R → R → Bool}
    (hπ : IsAdmissiblePolicy N req π) {k : ℕ} {S : Finset R} {r : R} {path : Fin k → Ω}
    (hS : IsFeasibleReqSet N req S) (hdisj : Disjoint S (pathRequests arr k r path))
    (hnodup : PathNodup arr k r path) :
    (∑ q ∈ S, (req q).utility) + policyPathProfit N req arr π k S r path ≤
      fullInfoOptValReal N req (S ∪ pathRequests arr k r path) := by
  have hfeasT : IsFeasibleReqSet N req (policyTerminalSet arr π k S r path) :=
    policy_terminal_feasible hπ k r path hS
  obtain ⟨x, t, hserv, _, hterm, _⟩ := exists_terminal_optimal hfeasT
  have hprofit :
      (∑ q ∈ S, (req q).utility) + policyPathProfit N req arr π k S r path =
        (∑ q ∈ policyTerminalSet arr π k S r path, (req q).utility) - routeCost N x := by
    rw [policyPathProfit_eq_payoffs_add_terminal, ← add_assoc,
      utility_add_policyPathPayoffs_eq_sum_terminal π k S r path hdisj hnodup,
      hterm, terminalPayoff_apply, sub_eq_add_neg]
  rw [hprofit]
  exact terminal_plus_utility_le_fullInfoReal
    (policyTerminalSet_subset_union_pathRequests arr π k S r path) hserv

/-- Pathwise full-information upper bound starting from `S = ∅` (decision time `θ = 1`):
along every sample path of distinct arrivals, any admissible policy's realized profit is at most
`fullInfoOptVal N req (pathRequests arr k r path)`. -/
theorem policyPathProfit_le_fullInfoOptVal [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {arr : ℕ → Ω → R} {π : ℕ → Finset R → R → Bool}
    (hπ : IsAdmissiblePolicy N req π) {k : ℕ} {r : R} {path : Fin k → Ω}
    (hroute : ∃ x t, RouteFeasible N x t) (hnodup : PathNodup arr k r path) :
    (policyPathProfit N req arr π k ∅ r path : WithBot ℝ) ≤
      fullInfoOptVal N req (pathRequests arr k r path) := by
  have h := policyPathProfit_add_utility_le_fullInfoOptVal hπ
    ((isFeasibleReqSet_empty_iff N req).mpr hroute) (Finset.disjoint_empty_left _) hnodup
  simpa only [Finset.sum_empty, zero_add, Finset.empty_union] using h

/-- Expected full-information upper bound (exact form including already-accepted utility):
under `Optimization.IsProbWeights`, the utility of `S` plus the optimal Bellman value is at most
the expected full-information optimum over `S ∪ pathRequests`. -/
theorem utility_add_bellmanValue_le_expected_fullInfo [Fintype Ω] [DecidableEq R]
    {N : DASNetwork V n} {req : R → DASRequest N} {w : ℕ → Ω → ℝ} {arr : ℕ → Ω → R}
    (hw : ∀ m, Optimization.IsProbWeights (w m)) {k : ℕ} {S : Finset R} {r : R}
    (hS : IsFeasibleReqSet N req S)
    (hdisj : ∀ path : Fin k → Ω, Disjoint S (pathRequests arr k r path))
    (hnodup : ∀ path : Fin k → Ω, PathNodup arr k r path) :
    (∑ q ∈ S, (req q).utility) + bellmanValueReal N req w arr k S r ≤
      ∑ path : Fin k → Ω,
        pathProb w k path * fullInfoOptValReal N req (S ∪ pathRequests arr k r path) := by
  let π := greedyBellmanPolicy N req w arr
  have hπ : IsAdmissiblePolicy N req π := greedyBellmanPolicy_isAdmissible N req w arr
  have hprob : Optimization.IsProbWeights (pathProb w k) := isProbWeights_pathProb hw k
  rw [← greedyBellmanPolicy_achieves N req w arr k S r,
    policyExpectedValue_eq_sum_pathProfit π hw k S r]
  have hconst :
      ∑ q ∈ S, (req q).utility =
        ∑ path : Fin k → Ω, pathProb w k path * (∑ q ∈ S, (req q).utility) := by
    rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun path _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (policyPathProfit_add_utility_le_fullInfoOptValReal hπ hS (hdisj path) (hnodup path))
    (hprob.nonneg path)

/-- Expected full-information upper bound from any feasible accepted set `S`: the Bellman value
is at most the expected full-information optimal profit over `S ∪ pathRequests`. -/
theorem bellmanValue_le_expected_fullInfo [Fintype Ω] [DecidableEq R]
    {N : DASNetwork V n} {req : R → DASRequest N} {w : ℕ → Ω → ℝ} {arr : ℕ → Ω → R}
    (hw : ∀ m, Optimization.IsProbWeights (w m)) {k : ℕ} {S : Finset R} {r : R}
    (hS : IsFeasibleReqSet N req S)
    (hdisj : ∀ path : Fin k → Ω, Disjoint S (pathRequests arr k r path))
    (hnodup : ∀ path : Fin k → Ω, PathNodup arr k r path) :
    bellmanValueReal N req w arr k S r ≤
      ∑ path : Fin k → Ω,
        pathProb w k path * fullInfoOptValReal N req (S ∪ pathRequests arr k r path) := by
  have hnonneg : 0 ≤ ∑ q ∈ S, (req q).utility :=
    Finset.sum_nonneg fun q _ => le_of_lt (req q).utility_pos
  linarith [utility_add_bellmanValue_le_expected_fullInfo hw hS hdisj hnodup]

/-- Full-information upper bound starting from `S = ∅` (initial decision time `θ = 1`):
the optimal dynamic MDP value is bounded above by the expected full-information MILP optimum
over sample paths of arriving requests. -/
theorem fullInfo_upper_bound_from_empty [Fintype Ω] [DecidableEq R]
    {N : DASNetwork V n} {req : R → DASRequest N} {w : ℕ → Ω → ℝ} {arr : ℕ → Ω → R}
    (hw : ∀ m, Optimization.IsProbWeights (w m)) {k : ℕ} {r : R}
    (hroute : ∃ x t, RouteFeasible N x t)
    (hnodup : ∀ path : Fin k → Ω, PathNodup arr k r path) :
    bellmanValueReal N req w arr k ∅ r ≤
      ∑ path : Fin k → Ω,
        pathProb w k path * fullInfoOptValReal N req (pathRequests arr k r path) := by
  have h := bellmanValue_le_expected_fullInfo hw
    ((isFeasibleReqSet_empty_iff N req).mpr hroute)
    (fun _ => Finset.disjoint_empty_left _) hnodup
  simpa only [Finset.empty_union] using h

end FullInfoUpperBound

end

end Papers.arxiv_2503_07812
