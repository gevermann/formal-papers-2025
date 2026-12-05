module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.FlowBalance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bellman Equations, Policy Evaluation, Visited-State Exactness, and Greedy Policy

Exact dynamic-programming Bellman equations, linear-programming upper-bound and exactness theorems,
structural monotonicity of the optimal and approximated value functions, Markov policy evaluation,
optimal Markov policy attainment, forward state-visitation probabilities, visited-state exactness
of optimal linear-program solutions, and greedy optimality and revenue sandwiching of the nonlinear
approximation policy from Sections 3.1–3.3, 4.2, 5.1, and 7.4 of `arXiv:2502.16830v1` (Daniel
Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis Function Generation for
Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».NRMNetwork.optValue_terminal`, `optValue_step`,
  `bellmanRHS_optValue_le`, `isLPFeasible_optValue`, `optValue_le_of_isLPFeasible_of_pos`,
  `optValue_le_of_isLPFeasible`, `optValue_zero_cap_le_of_isLPFeasible`, `isLPOptimal_optValue`,
  `eq_optValue_zero_cap_of_isLPOptimal`
- `Papers.«arxiv-2502.16830».NRMNetwork.optValue_antitone_time`, `optValue_nonneg`,
  `optValue_mono_state`, `optValue_le_unitStep`
- `Papers.«arxiv-2502.16830».NRMNetwork.policyValue`, `policyValue_eq_bellmanRHS`,
  `policyValue_terminal`, `policyValue_step`, `policyValue_le_optValue`,
  `policyValue_zero_cap_le_optValue`, `optPolicy`, `optPolicy_mem_feasibleActions`,
  `isFeasibleAction_optPolicy`, `policyValue_optPolicy_eq_optValue`
- `Papers.«arxiv-2502.16830».NRMNetwork.visitProb`, `visitProb_nonneg`,
  `visitProb_support_subset_stateSpace`, `eq_optValue_of_isLPOptimal_of_visitProb_pos`
- `Papers.«arxiv-2502.16830».optValue_le_discreteApproxValue_of_isAPFeasible`,
  `optValue_zero_cap_le_apObj_of_isAPFeasible`,
  `discreteApproxValue_antitone_time_of_isAPFeasible`,
  `discreteApproxValue_nonneg_of_isAPFeasible`
- `Papers.«arxiv-2502.16830».isFeasibleAction_nlaPolicy`, `nlaPolicy_mem_feasibleActions`,
  `bellmanRHS_discreteApproxValue_eq`, `bellmanRHS_le_nlaPolicy`,
  `sup'_bellmanRHS_discreteApproxValue_eq_nlaPolicy`,
  `policyValue_nlaPolicy_le_optValue_and_le_apObj`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.1 (`\label{sec:NRM}`, lines 330–345, `\eqref{OE}`, `\eqref{LP}`) and Section 3.3
  (line 424): `NRMNetwork.optValue_terminal`, `NRMNetwork.optValue_step`,
  `NRMNetwork.isLPFeasible_optValue`, `NRMNetwork.optValue_le_of_isLPFeasible`,
  `NRMNetwork.isLPOptimal_optValue`, `NRMNetwork.eq_optValue_zero_cap_of_isLPOptimal`,
  `NRMNetwork.policyValue`, `NRMNetwork.optPolicy`, `NRMNetwork.visitProb`,
  `NRMNetwork.eq_optValue_of_isLPOptimal_of_visitProb_pos`,
  `optValue_zero_cap_le_apObj_of_isAPFeasible`.
- Section 4.2 (`\label{sec:colgen}`, line 593) and Section 7.4 (line 900):
  `NRMNetwork.policyValue_le_optValue`, `NRMNetwork.policyValue_zero_cap_le_optValue`,
  `policyValue_nlaPolicy_le_optValue_and_le_apObj`.
- Section 5.1 (`\label{sec:heuristics}`, lines 700–709, `\eqref{u02}`, `\eqref{u01}`):
  `NRMNetwork.optValue_nonneg`, `NRMNetwork.optValue_antitone_time`,
  `NRMNetwork.optValue_mono_state`, `NRMNetwork.optValue_le_unitStep`,
  `discreteApproxValue_antitone_time_of_isAPFeasible`,
  `discreteApproxValue_nonneg_of_isAPFeasible`.
- Section 3.2 (`\label{sec:NLA}`, lines 386–396, `\eqref{policy}`):
  `isFeasibleAction_nlaPolicy`, `nlaPolicy_mem_feasibleActions`,
  `bellmanRHS_discreteApproxValue_eq`, `bellmanRHS_le_nlaPolicy`,
  `sup'_bellmanRHS_discreteApproxValue_eq_nlaPolicy`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

private lemma fin_backward_induction {τ : ℕ} {P : Fin τ → Prop}
    (hstep : ∀ t : Fin τ, (∀ h : t.val + 1 < τ, P ⟨t.val + 1, h⟩) → P t) (t : Fin τ) :
    P t := by
  suffices ∀ (k : ℕ) (s : Fin τ), τ - s.val = k → P s from this (τ - t.val) t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    exact fun s hsk ↦ hstep s fun hlt ↦ ih (τ - (s.val + 1)) (by omega) ⟨s.val + 1, hlt⟩ rfl

namespace NRMNetwork

/-! ### 1. Exact Bellman Characterization, `(LP)` Exactness, and `optValue` Monotonicity -/

section ExactBellmanAndMonotonicity

variable {ιRes ιProd : Type*} {τ : ℕ} (N : NRMNetwork ιRes ιProd τ)

/-- At the reject-all action `0`, the non-terminal Bellman operator evaluates to the next-period
value at the unchanged state `x`. -/
theorem bellmanRHS_zero_of_lt [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ)
    {t : Fin τ} (h : t.val + 1 < τ) (x : ιRes → ℕ) :
    N.bellmanRHS v t x 0 = v ⟨t.val + 1, h⟩ x := by
  rw [N.bellmanRHS_of_lt v h x 0]
  have hsum : (∑ j, N.arrivalProb t j *
      (N.fare j * ((0 : ιProd → ℕ) j : ℝ) + v ⟨t.val + 1, h⟩ (N.postSaleState x j 0))) =
      (∑ j, N.arrivalProb t j) * v ⟨t.val + 1, h⟩ x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add, N.postSaleState_zero]
  rw [hsum, ← add_mul, N.sum_arrivalProb_add_noArrivalProb t, one_mul]

/-- At the reject-all action `0`, the terminal Bellman operator vanishes. -/
theorem bellmanRHS_zero_of_not_lt [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ)
    {t : Fin τ} (h : ¬ (t.val + 1 < τ)) (x : ιRes → ℕ) :
    N.bellmanRHS v t x 0 = 0 := by
  rw [N.bellmanRHS_of_not_lt v h x 0]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.zero_apply, Nat.cast_zero, mul_zero]

private lemma bellmanRHS_mono_of_lt [Fintype ιProd] (hp : N.IsValidArrivalProb)
    {v w : Fin τ → (ιRes → ℕ) → ℝ} {t : Fin τ} (h : t.val + 1 < τ) {x y : ιRes → ℕ}
    {u : ιProd → ℕ} (hpost : ∀ j, v ⟨t.val + 1, h⟩ (N.postSaleState x j u) ≤
      w ⟨t.val + 1, h⟩ (N.postSaleState y j u))
    (hstay : v ⟨t.val + 1, h⟩ x ≤ w ⟨t.val + 1, h⟩ y) :
    N.bellmanRHS v t x u ≤ N.bellmanRHS w t y u := by
  rw [N.bellmanRHS_of_lt v h x u, N.bellmanRHS_of_lt w h y u]
  have hp_nonneg := (N.isValidArrivalProb_iff.mp hp).1
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
    (mul_le_mul_of_nonneg_left hstay (N.noArrivalProb_nonneg hp t))
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hpost j) _) (hp_nonneg t j)

/-- Terminal Bellman optimality equation for `N.optValue` when `¬ (t.val + 1 < τ)`. -/
theorem optValue_terminal [Fintype ιProd] {t : Fin τ} (h : ¬ (t.val + 1 < τ)) (x : ιRes → ℕ) :
    N.optValue t x = (N.feasibleActions x).sup' (N.feasibleActions_nonempty x) fun u ↦
      ∑ j, N.arrivalProb t j * N.fare j * (u j : ℝ) := by
  rw [N.optValue_eq_sup']
  exact Finset.sup'_congr (N.feasibleActions_nonempty x) rfl fun u _ ↦
    N.bellmanRHS_of_not_lt N.optValue h x u

/-- Recursive Bellman optimality equation for `N.optValue` when `t.val + 1 < τ`. -/
theorem optValue_step [Fintype ιProd] {t : Fin τ} (h : t.val + 1 < τ) (x : ιRes → ℕ) :
    N.optValue t x = (N.feasibleActions x).sup' (N.feasibleActions_nonempty x) fun u ↦
      (∑ j, N.arrivalProb t j *
        (N.fare j * (u j : ℝ) + N.optValue ⟨t.val + 1, h⟩ (N.postSaleState x j u))) +
        N.noArrivalProb t * N.optValue ⟨t.val + 1, h⟩ x := by
  rw [N.optValue_eq_sup']
  exact Finset.sup'_congr (N.feasibleActions_nonempty x) rfl fun u _ ↦
    N.bellmanRHS_of_lt N.optValue h x u

/-- Every feasible action `u ∈ N.feasibleActions x` yields a Bellman return at most
`N.optValue t x`. -/
theorem bellmanRHS_optValue_le [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ)
    {u : ιProd → ℕ} (hu : u ∈ N.feasibleActions x) :
    N.bellmanRHS N.optValue t x u ≤ N.optValue t x := by
  rw [N.optValue_eq_sup']
  exact Finset.le_sup' (N.bellmanRHS N.optValue t x) hu

/-- The exact dynamic-programming value function `N.optValue` satisfies `N.IsLPFeasible`. -/
theorem isLPFeasible_optValue [Fintype ιRes] [Fintype ιProd] : N.IsLPFeasible N.optValue := by
  rw [N.isLPFeasible_iff]
  intro t p hp
  rw [N.mem_feasiblePairs_iff, ← N.mem_feasibleActions_iff] at hp
  exact N.bellmanRHS_optValue_le t p.1 hp.2

private lemma optValue_le_step [Fintype ιRes] [Fintype ιProd] (hp : N.IsValidArrivalProb)
    {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPFeasible v) {t : Fin τ} {x : ιRes → ℕ}
    (hx : x ∈ N.stateSpace t) (hnext : ∀ h : t.val + 1 < τ, ∀ y ∈ N.stateGrid,
      N.optValue ⟨t.val + 1, h⟩ y ≤ v ⟨t.val + 1, h⟩ y) :
    N.optValue t x ≤ v t x := by
  rw [N.optValue_eq_sup']
  refine Finset.sup'_le (N.feasibleActions_nonempty x) _ fun u hu ↦ ?_
  have hpair : (x, u) ∈ N.feasiblePairs t :=
    N.mem_feasiblePairs_iff.mpr ⟨hx, N.mem_feasibleActions_iff.mp hu⟩
  refine le_trans ?_ (N.isLPFeasible_iff.mp hv t (x, u) hpair)
  by_cases hlt : t.val + 1 < τ
  · have hxg : x ∈ N.stateGrid := N.stateSpace_subset_stateGrid t hx
    exact N.bellmanRHS_mono_of_lt hp hlt
      (fun j ↦ hnext hlt _ (N.postSaleState_mem_stateGrid hxg j u)) (hnext hlt x hxg)
  · rw [N.bellmanRHS_of_not_lt N.optValue hlt x u, N.bellmanRHS_of_not_lt v hlt x u]

/-- Under valid arrival probabilities, every `IsLPFeasible` value function `v` bounds `N.optValue`
from above across `N.stateGrid` at all periods `0 < t.val`. -/
theorem optValue_le_of_isLPFeasible_of_pos [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPFeasible v)
    {t : Fin τ} (ht : 0 < t.val) {x : ιRes → ℕ} (hx : x ∈ N.stateGrid) :
    N.optValue t x ≤ v t x := by
  refine (fin_backward_induction (P := fun s ↦ 0 < s.val → ∀ y ∈ N.stateGrid,
    N.optValue s y ≤ v s y) (fun s ih hs y hy ↦ ?_) t) ht x hx
  have hy_space : y ∈ N.stateSpace s := by rw [N.stateSpace_of_pos hs]; exact hy
  exact N.optValue_le_step hp hv hy_space fun hlt z hz ↦ ih hlt (Nat.succ_pos _) z hz

/-- Under valid arrival probabilities, every `IsLPFeasible` value function `v` bounds `N.optValue`
from above on `N.stateSpace t` at every period `t`. -/
theorem optValue_le_of_isLPFeasible [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPFeasible v)
    (t : Fin τ) {x : ιRes → ℕ} (hx : x ∈ N.stateSpace t) :
    N.optValue t x ≤ v t x :=
  N.optValue_le_step hp hv hx fun _ _ hy ↦
    N.optValue_le_of_isLPFeasible_of_pos hp hv (Nat.succ_pos _) hy

/-- Under valid arrival probabilities, every `IsLPFeasible` value function `v` upper-bounds the
initial full-capacity optimal expected revenue `N.optValue 0 N.cap`. -/
theorem optValue_zero_cap_le_of_isLPFeasible [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPFeasible v) :
    N.optValue 0 N.cap ≤ v 0 N.cap :=
  N.optValue_le_of_isLPFeasible hp hv 0 (N.cap_mem_stateSpace 0)

/-- Under valid arrival probabilities, `N.optValue` is optimal for the exact linear program. -/
theorem isLPOptimal_optValue [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) : N.IsLPOptimal N.optValue :=
  N.isLPOptimal_iff.mpr ⟨N.isLPFeasible_optValue,
    fun _ hv' ↦ N.optValue_zero_cap_le_of_isLPFeasible hp hv'⟩

/-- Every optimal solution `v` to the exact linear program coincides with `N.optValue` at period
`0` and initial full capacity `N.cap`. -/
theorem eq_optValue_zero_cap_of_isLPOptimal [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPOptimal v) :
    v 0 N.cap = N.optValue 0 N.cap := by
  rw [N.isLPOptimal_iff] at hv
  exact le_antisymm (hv.2 N.optValue N.isLPFeasible_optValue)
    (N.optValue_zero_cap_le_of_isLPFeasible hp hv.1)

/-- The optimal value function `N.optValue` is antitone over time for any fixed state `x`. -/
theorem optValue_antitone_time [Fintype ιProd] {t : Fin τ} (h : t.val + 1 < τ) (x : ιRes → ℕ) :
    N.optValue ⟨t.val + 1, h⟩ x ≤ N.optValue t x := by
  rw [← N.bellmanRHS_zero_of_lt N.optValue h x]
  exact N.bellmanRHS_optValue_le t x (N.zero_mem_feasibleActions x)

/-- The optimal value function `N.optValue` is non-negative at every period `t` and state `x`. -/
theorem optValue_nonneg [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) : 0 ≤ N.optValue t x := by
  refine fin_backward_induction (P := fun s ↦ 0 ≤ N.optValue s x) (fun s ih ↦ ?_) t
  by_cases hlt : s.val + 1 < τ
  · exact le_trans (ih hlt) (N.optValue_antitone_time hlt x)
  · rw [← N.bellmanRHS_zero_of_not_lt N.optValue hlt x]
    exact N.bellmanRHS_optValue_le s x (N.zero_mem_feasibleActions x)

/-- Under valid arrival probabilities, `N.optValue t` is componentwise monotone in the remaining
resource vector `x`. -/
theorem optValue_mono_state [Fintype ιProd] (hp : N.IsValidArrivalProb)
    (t : Fin τ) {x y : ιRes → ℕ} (hxy : x ≤ y) : N.optValue t x ≤ N.optValue t y := by
  refine (fin_backward_induction (P := fun s ↦ ∀ {x' y' : ιRes → ℕ}, x' ≤ y' →
    N.optValue s x' ≤ N.optValue s y') (fun s ih x' y' hxy' ↦ ?_) t) hxy
  rw [N.optValue_eq_sup']
  refine Finset.sup'_le (N.feasibleActions_nonempty x') _ fun u hu ↦ ?_
  have hu_feas := N.mem_feasibleActions_iff.mp hu
  have hu_y : u ∈ N.feasibleActions y' := by
    rw [N.mem_feasibleActions_iff]
    rw [N.isFeasibleAction_iff] at hu_feas ⊢
    exact ⟨hu_feas.1, fun i j ↦ (hu_feas.2 i j).trans (hxy' i)⟩
  refine le_trans ?_ (N.bellmanRHS_optValue_le s y' hu_y)
  by_cases hlt : s.val + 1 < τ
  · refine N.bellmanRHS_mono_of_lt hp hlt (fun j ↦ ih hlt fun i ↦ ?_) (ih hlt hxy')
    rw [N.postSaleState_apply, N.postSaleState_apply]
    exact Nat.sub_le_sub_right (hxy' i) _
  · rw [N.bellmanRHS_of_not_lt N.optValue hlt x' u, N.bellmanRHS_of_not_lt N.optValue hlt y' u]

/-- Adding one unit of resource `i` (`unitStep i x`) never decreases `N.optValue t` under valid
arrival probabilities. -/
theorem optValue_le_unitStep [Fintype ιProd] (hp : N.IsValidArrivalProb)
    (t : Fin τ) (i : ιRes) (x : ιRes → ℕ) : N.optValue t x ≤ N.optValue t (unitStep i x) := by
  refine N.optValue_mono_state hp t fun s ↦ ?_
  by_cases hs : s = i
  · subst hs; rw [unitStep_self]; exact Nat.le_succ _
  · rw [unitStep_of_ne hs]

end ExactBellmanAndMonotonicity

/-! ### 2. Markov Policy Evaluation, Optimal Policy, and Visited-State `(LP)` Exactness -/

section MarkovPolicyAndVisitedStates

variable {ιRes ιProd : Type*} {τ : ℕ} (N : NRMNetwork ιRes ιProd τ)

private noncomputable def policyValueAux [Fintype ιProd] (M : NRMNetwork ιRes ιProd τ)
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) (t : ℕ) (ht : t < τ) (x : ιRes → ℕ) : ℝ :=
  let u := π ⟨t, ht⟩ x
  if h : t + 1 < τ then
    (∑ j, M.arrivalProb ⟨t, ht⟩ j *
      (M.fare j * (u j : ℝ) + policyValueAux M π (t + 1) h (M.postSaleState x j u))) +
      M.noArrivalProb ⟨t, ht⟩ * policyValueAux M π (t + 1) h x
  else
    ∑ j, M.arrivalProb ⟨t, ht⟩ j * M.fare j * (u j : ℝ)
termination_by τ - t

/-- Expected cumulative revenue from period `t` and resource state `x` onward under a Markov
control policy `π`, defined by backward recursion from the terminal period. -/
noncomputable def policyValue [Fintype ιProd] (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ)
    (t : Fin τ) (x : ιRes → ℕ) : ℝ :=
  policyValueAux N π t.val t.isLt x

/-- One-step Bellman evaluation equation for `N.policyValue π` at every period `t` and state `x`. -/
theorem policyValue_eq_bellmanRHS [Fintype ιProd] (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ)
    (t : Fin τ) (x : ιRes → ℕ) :
    N.policyValue π t x = N.bellmanRHS (N.policyValue π) t x (π t x) := by
  unfold policyValue
  rw [policyValueAux, N.bellmanRHS_def]

/-- Terminal-period evaluation of `N.policyValue π` when `¬ (t.val + 1 < τ)`. -/
theorem policyValue_terminal [Fintype ιProd] (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ)
    {t : Fin τ} (h : ¬ (t.val + 1 < τ)) (x : ιRes → ℕ) :
    N.policyValue π t x = ∑ j, N.arrivalProb t j * N.fare j * (π t x j : ℝ) := by
  rw [N.policyValue_eq_bellmanRHS, N.bellmanRHS_of_not_lt _ h]

/-- Non-terminal recursive evaluation of `N.policyValue π` when `t.val + 1 < τ`. -/
theorem policyValue_step [Fintype ιProd] (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ)
    {t : Fin τ} (h : t.val + 1 < τ) (x : ιRes → ℕ) :
    N.policyValue π t x =
      (∑ j, N.arrivalProb t j *
        (N.fare j * (π t x j : ℝ) +
          N.policyValue π ⟨t.val + 1, h⟩ (N.postSaleState x j (π t x)))) +
        N.noArrivalProb t * N.policyValue π ⟨t.val + 1, h⟩ x := by
  rw [N.policyValue_eq_bellmanRHS, N.bellmanRHS_of_lt _ h]

/-- Under valid arrival probabilities, every Markov policy `π` that selects feasible actions across
`N.stateGrid` achieves expected revenue at most `N.optValue t x` on `N.stateGrid`. -/
theorem policyValue_le_optValue [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {π : Fin τ → (ιRes → ℕ) → ιProd → ℕ}
    (hfeas : ∀ s, ∀ y ∈ N.stateGrid, N.IsFeasibleAction y (π s y)) :
    ∀ (t : Fin τ), ∀ x ∈ N.stateGrid, N.policyValue π t x ≤ N.optValue t x := by
  intro t x hx
  refine (fin_backward_induction (P := fun s ↦ ∀ y ∈ N.stateGrid,
    N.policyValue π s y ≤ N.optValue s y) (fun s ih y hy ↦ ?_) t) x hx
  rw [N.policyValue_eq_bellmanRHS]
  have hu : π s y ∈ N.feasibleActions y := N.mem_feasibleActions_iff.mpr (hfeas s y hy)
  refine le_trans ?_ (N.bellmanRHS_optValue_le s y hu)
  by_cases hlt : s.val + 1 < τ
  · exact N.bellmanRHS_mono_of_lt hp hlt
      (fun j ↦ ih hlt _ (N.postSaleState_mem_stateGrid hy j (π s y))) (ih hlt y hy)
  · rw [N.bellmanRHS_of_not_lt _ hlt, N.bellmanRHS_of_not_lt _ hlt]

/-- Under valid arrival probabilities, every feasible Markov policy `π` achieves initial expected
revenue at `(0, N.cap)` at most `N.optValue 0 N.cap`. -/
theorem policyValue_zero_cap_le_optValue [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {π : Fin τ → (ιRes → ℕ) → ιProd → ℕ}
    (hfeas : ∀ s, ∀ y ∈ N.stateGrid, N.IsFeasibleAction y (π s y)) :
    N.policyValue π 0 N.cap ≤ N.optValue 0 N.cap :=
  N.policyValue_le_optValue hp hfeas 0 N.cap N.cap_mem_stateGrid

private lemma exists_optPolicy_aux [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    ∃ u ∈ N.feasibleActions x, N.bellmanRHS N.optValue t x u = N.optValue t x := by
  obtain ⟨u, hu, hsup⟩ :=
    Finset.exists_mem_eq_sup' (N.feasibleActions_nonempty x) (N.bellmanRHS N.optValue t x)
  exact ⟨u, hu, by rw [N.optValue_eq_sup', hsup]⟩

/-- Optimal Markov control policy choosing at each period `t` and state `x` a feasible action in
`N.feasibleActions x` that maximizes `N.bellmanRHS N.optValue t x`. -/
noncomputable def optPolicy [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) : ιProd → ℕ :=
  (N.exists_optPolicy_aux t x).choose

/-- At every `(t, x)`, the optimal Markov policy `N.optPolicy t x` belongs to
`N.feasibleActions x`. -/
theorem optPolicy_mem_feasibleActions [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    N.optPolicy t x ∈ N.feasibleActions x :=
  (N.exists_optPolicy_aux t x).choose_spec.1

/-- At every `(t, x)`, the optimal Markov policy `N.optPolicy t x` satisfies
`N.IsFeasibleAction x`. -/
theorem isFeasibleAction_optPolicy [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    N.IsFeasibleAction x (N.optPolicy t x) :=
  N.mem_feasibleActions_iff.mp (N.optPolicy_mem_feasibleActions t x)

/-- At every `(t, x)`, `N.optPolicy t x` attains the optimal Bellman return `N.optValue t x`. -/
theorem bellmanRHS_optValue_optPolicy [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    N.bellmanRHS N.optValue t x (N.optPolicy t x) = N.optValue t x :=
  (N.exists_optPolicy_aux t x).choose_spec.2

/-- Evaluating `N.optPolicy` recovers the exact optimal value function `N.optValue` at every period
`t` and state `x`. -/
theorem policyValue_optPolicy_eq_optValue [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    N.policyValue N.optPolicy t x = N.optValue t x := by
  refine (fin_backward_induction (P := fun s ↦ ∀ y,
    N.policyValue N.optPolicy s y = N.optValue s y) (fun s ih y ↦ ?_) t) x
  rw [N.policyValue_eq_bellmanRHS, ← N.bellmanRHS_optValue_optPolicy s y]
  by_cases hlt : s.val + 1 < τ
  · simp only [N.bellmanRHS_of_lt _ hlt, ih hlt]
  · simp only [N.bellmanRHS_of_not_lt _ hlt]

private noncomputable def visitProbAux [Fintype ιRes] [Fintype ιProd]
    (M : NRMNetwork ιRes ιProd τ) (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) :
    (n : ℕ) → (hn : n < τ) → (ιRes → ℕ) → ℝ
  | 0, _, y => if y = M.cap then 1 else 0
  | s + 1, hn, y =>
    let tPrev : Fin τ := ⟨s, Nat.lt_of_succ_lt hn⟩
    ∑ x ∈ M.stateSpace tPrev, visitProbAux M π s (Nat.lt_of_succ_lt hn) x *
      ((∑ j, if M.postSaleState x j (π tPrev x) = y then M.arrivalProb tPrev j else 0) +
        if x = y then M.noArrivalProb tPrev else 0)

/-- State-visitation probability distribution at period `t` induced by starting at full capacity
`N.cap` at `t.val = 0` and following the Markov policy `π` forward across periods. -/
noncomputable def visitProb [Fintype ιRes] [Fintype ιProd]
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) : Fin τ → (ιRes → ℕ) → ℝ :=
  fun t y ↦ visitProbAux N π t.val t.isLt y

/-- At `t.val = 0`, `N.visitProb π t` is the unit point mass concentrated at `N.cap`. -/
theorem visitProb_of_val_eq_zero [Fintype ιRes] [Fintype ιProd]
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) {t : Fin τ} (ht : t.val = 0) (y : ιRes → ℕ) :
    N.visitProb π t y = if y = N.cap then 1 else 0 := by
  rcases t with ⟨_, _⟩; subst ht; rfl

/-- At period `0`, `N.visitProb π 0 y` equals `1` if `y = N.cap` and `0` otherwise. -/
@[simp]
theorem visitProb_zero [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) (y : ιRes → ℕ) :
    N.visitProb π 0 y = if y = N.cap then 1 else 0 :=
  N.visitProb_of_val_eq_zero π rfl y

/-- Forward one-step recursion expressing `N.visitProb π ⟨s + 1, h⟩ y` in terms of period-`s`
visitation probabilities and transition probabilities under `π`. -/
theorem visitProb_succ [Fintype ιRes] [Fintype ιProd]
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) {s : ℕ} (h : s + 1 < τ) (y : ιRes → ℕ) :
    N.visitProb π ⟨s + 1, h⟩ y =
      ∑ x ∈ N.stateSpace ⟨s, Nat.lt_of_succ_lt h⟩,
        N.visitProb π ⟨s, Nat.lt_of_succ_lt h⟩ x *
          ((∑ j, if N.postSaleState x j (π ⟨s, Nat.lt_of_succ_lt h⟩ x) = y then
              N.arrivalProb ⟨s, Nat.lt_of_succ_lt h⟩ j else 0) +
            if x = y then N.noArrivalProb ⟨s, Nat.lt_of_succ_lt h⟩ else 0) := by rfl

/-- Under valid arrival probabilities, `N.visitProb π t y` is non-negative at every `(t, y)`. -/
theorem visitProb_nonneg [Fintype ιRes] [Fintype ιProd] (hp : N.IsValidArrivalProb)
    (π : Fin τ → (ιRes → ℕ) → ιProd → ℕ) (t : Fin τ) (y : ιRes → ℕ) :
    0 ≤ N.visitProb π t y := by
  rcases t with ⟨n, hn⟩
  induction n generalizing y with
  | zero => rw [N.visitProb_of_val_eq_zero π rfl]; split_ifs <;> linarith
  | succ s ih =>
    rw [N.visitProb_succ π hn]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x (Nat.lt_of_succ_lt hn)) ?_
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
    · split_ifs; exacts [(N.isValidArrivalProb_iff.mp hp).1 _ j, le_rfl]
    · split_ifs; exacts [N.noArrivalProb_nonneg hp _, le_rfl]

/-- For any feasible Markov policy `π`, every state `y` visited with strictly positive probability
at period `t` belongs to `N.stateSpace t`. -/
theorem visitProb_support_subset_stateSpace [Fintype ιRes] [Fintype ιProd]
    {π : Fin τ → (ιRes → ℕ) → ιProd → ℕ}
    (hfeas : ∀ s, ∀ x ∈ N.stateSpace s, N.IsFeasibleAction x (π s x))
    (t : Fin τ) {y : ιRes → ℕ} (hy : 0 < N.visitProb π t y) :
    y ∈ N.stateSpace t := by
  rcases t with ⟨n, hn⟩
  cases n with
  | zero =>
    rw [N.visitProb_of_val_eq_zero π rfl] at hy
    split_ifs at hy with hyc
    · subst hyc; exact N.cap_mem_stateSpace _
    · linarith
  | succ s =>
    let tPrev : Fin τ := ⟨s, Nat.lt_of_succ_lt hn⟩
    rw [N.stateSpace_of_pos (Nat.succ_pos s)]; rw [N.visitProb_succ π hn] at hy
    obtain ⟨x, hx, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
    have htrans_ne := (mul_ne_zero_iff.mp hmul_ne).2
    have hxg : x ∈ N.stateGrid := N.stateSpace_subset_stateGrid tPrev hx
    by_cases hxy : x = y
    · exact hxy ▸ hxg
    · simp only [hxy, ↓reduceIte, add_zero] at htrans_ne
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrans_ne
      split_ifs at hj_ne with hpost
      · subst hpost
        have hu := (N.isFeasibleAction_iff.mp (hfeas tPrev x hx)).2
        rw [N.mem_stateGrid_iff]
        intro i
        have hreal := congrFun (N.realVec_postSaleState hu j) i
        simp only [realVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          N.colVec_apply] at hreal
        have hnonneg : 0 ≤ (π tPrev x j : ℝ) * (N.consumption i j : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hxcap : (x i : ℝ) ≤ (N.cap i : ℝ) := Nat.cast_le.mpr (N.mem_stateGrid_iff.mp hxg i)
        exact (Nat.cast_le (α := ℝ)).mp (by linarith)
      · exact absurd rfl hj_ne

/-- Every optimal solution `v` to the exact linear program agrees with `N.optValue` at every period
`t` and state `y` visited with strictly positive probability under `N.optPolicy`. -/
theorem eq_optValue_of_isLPOptimal_of_visitProb_pos [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (hp : N.IsValidArrivalProb) {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPOptimal v)
    (t : Fin τ) (y : ιRes → ℕ) (hy : 0 < N.visitProb N.optPolicy t y) :
    v t y = N.optValue t y := by
  have hv_feas : N.IsLPFeasible v := (N.isLPOptimal_iff.mp hv).1
  rcases t with ⟨n, hn⟩
  induction n generalizing y with
  | zero =>
    rw [N.visitProb_of_val_eq_zero N.optPolicy rfl] at hy
    split_ifs at hy with hyc
    · subst hyc
      rw [show (⟨0, hn⟩ : Fin τ) = 0 from Fin.ext rfl]
      exact N.eq_optValue_zero_cap_of_isLPOptimal hp hv
    · linarith
  | succ s ih =>
    let tPrev : Fin τ := ⟨s, Nat.lt_of_succ_lt hn⟩
    let tCurr : Fin τ := ⟨s + 1, hn⟩
    rw [N.visitProb_succ N.optPolicy hn] at hy
    obtain ⟨x, hx, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
    have ⟨hvis_ne, htrans_ne⟩ := mul_ne_zero_iff.mp hmul_ne
    have hvx : v tPrev x = N.optValue tPrev x := ih x (Nat.lt_of_succ_lt hn)
      (lt_of_le_of_ne (N.visitProb_nonneg hp N.optPolicy tPrev x) hvis_ne.symm)
    let u := N.optPolicy tPrev x
    have hpair : (x, u) ∈ N.feasiblePairs tPrev :=
      N.mem_feasiblePairs_iff.mpr ⟨hx, N.isFeasibleAction_optPolicy tPrev x⟩
    have hbell_le : N.bellmanRHS v tPrev x u ≤ N.bellmanRHS N.optValue tPrev x u := by
      have hv_step := N.isLPFeasible_iff.mp hv_feas tPrev (x, u) hpair
      rwa [hvx, ← N.bellmanRHS_optValue_optPolicy tPrev x] at hv_step
    let Δ : (ιRes → ℕ) → ℝ := fun z ↦ v tCurr z - N.optValue tCurr z
    have hΔ_nonneg : ∀ z ∈ N.stateGrid, 0 ≤ Δ z := fun z hz ↦
      sub_nonneg.mpr (N.optValue_le_of_isLPFeasible_of_pos hp hv_feas (Nat.succ_pos s) hz)
    have hxg : x ∈ N.stateGrid := N.stateSpace_subset_stateGrid tPrev hx
    have hdiff : (∑ j, N.arrivalProb tPrev j * Δ (N.postSaleState x j u)) +
        N.noArrivalProb tPrev * Δ x =
        N.bellmanRHS v tPrev x u - N.bellmanRHS N.optValue tPrev x u := by
      rw [N.bellmanRHS_of_lt v hn x u, N.bellmanRHS_of_lt N.optValue hn x u]
      have hsum : (∑ j, N.arrivalProb tPrev j * Δ (N.postSaleState x j u)) =
          (∑ j, N.arrivalProb tPrev j *
            (N.fare j * (u j : ℝ) + v tCurr (N.postSaleState x j u))) -
          ∑ j, N.arrivalProb tPrev j *
            (N.fare j * (u j : ℝ) + N.optValue tCurr (N.postSaleState x j u)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Δ]; ring
      dsimp only [Δ]; linarith
    have hterm_nonneg : ∀ j, 0 ≤ N.arrivalProb tPrev j * Δ (N.postSaleState x j u) := fun j ↦
      mul_nonneg ((N.isValidArrivalProb_iff.mp hp).1 tPrev j)
        (hΔ_nonneg _ (N.postSaleState_mem_stateGrid hxg j u))
    have hsum_nonneg : 0 ≤ ∑ j, N.arrivalProb tPrev j * Δ (N.postSaleState x j u) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
    have hstay_nonneg : 0 ≤ N.noArrivalProb tPrev * Δ x :=
      mul_nonneg (N.noArrivalProb_nonneg hp tPrev) (hΔ_nonneg x hxg)
    have hsum_zero : ∑ j, N.arrivalProb tPrev j * Δ (N.postSaleState x j u) = 0 := by linarith
    have hstay_zero : N.noArrivalProb tPrev * Δ x = 0 := by linarith
    by_cases hstay_ite : (if x = y then N.noArrivalProb tPrev else 0) = 0
    · rw [hstay_ite, add_zero] at htrans_ne
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrans_ne
      split_ifs at hj_ne with hpost
      · subst hpost
        have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nonneg j').mp
          hsum_zero j (Finset.mem_univ j)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hj_zero).resolve_left hj_ne)
      · exact absurd rfl hj_ne
    · split_ifs at hstay_ite with hxy
      · subst hxy; exact sub_eq_zero.mp ((mul_eq_zero.mp hstay_zero).resolve_left hstay_ite)
      · exact absurd rfl hstay_ite

end MarkovPolicyAndVisitedStates

end NRMNetwork

/-! ### 3. Approximate Program Upper Bound and Redundancy of Nonnegativity / Time-Monotonicity -/

section ApproximateBoundsAndRedundancy

variable {ιRes ιProd : Type*} {τ K : ℕ} [Fintype ιRes] [Fintype ιProd]
  {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
  {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
  {β : Fin K → ιRes → ℝ}

/-- Every `IsAPFeasible` solution upper-bounds `N.optValue t x` across all `x ∈ N.stateSpace t`
under valid arrival probabilities. -/
theorem optValue_le_discreteApproxValue_of_isAPFeasible (hp : N.IsValidArrivalProb)
    (hfeas : IsAPFeasible N ψ φ ξ V β) (t : Fin τ) {x : ιRes → ℕ} (hx : x ∈ N.stateSpace t) :
    N.optValue t x ≤ discreteApproxValue ψ φ ξ V β t x :=
  N.optValue_le_of_isLPFeasible hp ((isAPFeasible_iff_isLPFeasible N ψ φ ξ V β).mp hfeas) t hx

/-- Every `IsAPFeasible` solution yields an objective `apObj` that upper-bounds
`N.optValue 0 N.cap` under valid arrival probabilities. -/
theorem optValue_zero_cap_le_apObj_of_isAPFeasible [NeZero τ] (hp : N.IsValidArrivalProb)
    (hfeas : IsAPFeasible N ψ φ ξ V β) : N.optValue 0 N.cap ≤ apObj N ψ φ ξ V β := by
  rw [apObj_def]
  exact optValue_le_discreteApproxValue_of_isAPFeasible hp hfeas 0 (N.cap_mem_stateSpace 0)

/-- Time-monotonicity of `discreteApproxValue` holds automatically on `N.stateSpace t` for any
`IsAPFeasible` solution via the `u = 0` constraint in `N.feasiblePairs t`. -/
theorem discreteApproxValue_antitone_time_of_isAPFeasible (hfeas : IsAPFeasible N ψ φ ξ V β)
    {t : Fin τ} (h : t.val + 1 < τ) {x : ιRes → ℕ} (hx : x ∈ N.stateSpace t) :
    discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ x ≤ discreteApproxValue ψ φ ξ V β t x := by
  have hpair : (x, (0 : ιProd → ℕ)) ∈ N.feasiblePairs t :=
    N.mem_feasiblePairs_iff.mpr ⟨hx, N.isFeasibleAction_zero x⟩
  have hslack := isAPFeasible_iff.mp hfeas t (x, 0) hpair
  rwa [apSlack_def, N.bellmanRHS_zero_of_lt (discreteApproxValue ψ φ ξ V β) h x,
    sub_nonneg] at hslack

/-- Non-negativity of `discreteApproxValue` holds automatically on `N.stateSpace t` for any
`IsAPFeasible` solution via backward induction along the `u = 0` constraints. -/
theorem discreteApproxValue_nonneg_of_isAPFeasible (hfeas : IsAPFeasible N ψ φ ξ V β)
    (t : Fin τ) {x : ιRes → ℕ} (hx : x ∈ N.stateSpace t) :
    0 ≤ discreteApproxValue ψ φ ξ V β t x := by
  refine (fin_backward_induction (P := fun s ↦ ∀ y ∈ N.stateSpace s,
    0 ≤ discreteApproxValue ψ φ ξ V β s y) (fun s ih y hy ↦ ?_) t) x hx
  by_cases hlt : s.val + 1 < τ
  · have hy_next : y ∈ N.stateSpace ⟨s.val + 1, hlt⟩ := by
      rw [N.stateSpace_of_pos (Nat.succ_pos _)]; exact N.stateSpace_subset_stateGrid s hy
    exact (ih hlt y hy_next).trans
      (discreteApproxValue_antitone_time_of_isAPFeasible hfeas hlt hy)
  · have hpair : (y, (0 : ιProd → ℕ)) ∈ N.feasiblePairs s :=
      N.mem_feasiblePairs_iff.mpr ⟨hy, N.isFeasibleAction_zero y⟩
    have hslack := isAPFeasible_iff.mp hfeas s (y, 0) hpair
    rwa [apSlack_def, N.bellmanRHS_zero_of_not_lt (discreteApproxValue ψ φ ξ V β) hlt y,
      sub_zero] at hslack

end ApproximateBoundsAndRedundancy

/-! ### 4. Feasibility, Greedy Optimality, and Revenue Bounds of the `(NLA)` Policy -/

section GreedyPolicy

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- The greedy opportunity-cost policy `nlaPolicy` satisfies binary and capacity feasibility at
every period `t` and resource state `x`. -/
theorem isFeasibleAction_nlaPolicy (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) (x : ιRes → ℕ) :
    N.IsFeasibleAction x (nlaPolicy N ψ φ V β t x) := by
  rw [N.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases h : (∀ i, N.consumption i j ≤ x i) ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j
    · exact Or.inr ((nlaPolicy_eq_one_iff N ψ φ V β t x j).mpr h)
    · exact Or.inl ((nlaPolicy_eq_zero_iff N ψ φ V β t x j).mpr h)
  · by_cases h : (∀ i', N.consumption i' j ≤ x i') ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j
    · rw [(nlaPolicy_eq_one_iff N ψ φ V β t x j).mpr h, one_mul]; exact h.1 i
    · rw [(nlaPolicy_eq_zero_iff N ψ φ V β t x j).mpr h, zero_mul]; exact Nat.zero_le _

/-- The greedy policy `nlaPolicy N ψ φ V β t x` belongs to `N.feasibleActions x`. -/
theorem nlaPolicy_mem_feasibleActions [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) (x : ιRes → ℕ) :
    nlaPolicy N ψ φ V β t x ∈ N.feasibleActions x :=
  N.mem_feasibleActions_iff.mpr (isFeasibleAction_nlaPolicy N ψ φ V β t x)

private lemma discreteApproxValue_postSaleState_eq (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {t : Fin τ} (h : t.val + 1 < τ) {x : ιRes → ℕ} {u : ιProd → ℕ}
    (hu : N.IsFeasibleAction x u) (j : ιProd) :
    discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ (N.postSaleState x j u) =
      discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ x -
        (u j : ℝ) * nlaOpportunityCost N ψ φ V β t x j := by
  have ⟨hbin, hle⟩ := N.isFeasibleAction_iff.mp hu
  rcases (NRMNetwork.isBinaryAction_iff.mp hbin) j with hj0 | hj1
  · have hpost : N.postSaleState x j u = x := by
      ext i; rw [N.postSaleState_apply, hj0, zero_mul, Nat.sub_zero]
    rw [hpost, hj0, Nat.cast_zero, zero_mul, sub_zero]
  · rw [discreteApproxValue_def, discreteApproxValue_def, N.realVec_postSaleState hle j,
      hj1, Nat.cast_one, one_smul, one_mul, approxValue_apply, approxValue_apply,
      nlaOpportunityCost_of_lt N ψ φ V β h x j]
    have hsum : (∑ k : Fin K, V ⟨t.val + 1, h⟩ k * φ (realVec x) (β k)) -
        ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
          (φ (realVec x) (β k) - φ (realVec x - N.colVec j) (β k)) =
        ∑ k : Fin K, V ⟨t.val + 1, h⟩ k * φ (realVec x - N.colVec j) (β k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

/-- Decomposition of the one-step Bellman return under `discreteApproxValue` into the no-sale
baseline return plus expected net surplus over `nlaOpportunityCost`. -/
theorem bellmanRHS_discreteApproxValue_eq [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) {u : ιProd → ℕ} (hu : u ∈ N.feasibleActions x) :
    N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x u =
      N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x 0 +
        ∑ j, N.arrivalProb t j * (u j : ℝ) *
          (N.fare j - nlaOpportunityCost N ψ φ V β t x j) := by
  have hu_feas := N.mem_feasibleActions_iff.mp hu
  by_cases h : t.val + 1 < τ
  · rw [N.bellmanRHS_of_lt _ h x u, N.bellmanRHS_zero_of_lt _ h x]
    have hsum : ∑ j, N.arrivalProb t j * (N.fare j * (u j : ℝ) +
          discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ (N.postSaleState x j u)) =
        (∑ j, N.arrivalProb t j * (u j : ℝ) * (N.fare j - nlaOpportunityCost N ψ φ V β t x j)) +
          (∑ j, N.arrivalProb t j) * discreteApproxValue ψ φ ξ V β ⟨t.val + 1, h⟩ x := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [discreteApproxValue_postSaleState_eq N ψ φ ξ V β h hu_feas j]; ring
    rw [hsum, add_assoc, ← add_mul, N.sum_arrivalProb_add_noArrivalProb t, one_mul, add_comm]
  · rw [N.bellmanRHS_of_not_lt _ h x u, N.bellmanRHS_zero_of_not_lt _ h x, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nlaOpportunityCost_of_not_lt N ψ φ V β h x j, sub_zero]; ring

/-- Under valid arrival probabilities, `nlaPolicy` maximizes the one-step Bellman return
`N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x` over all `u ∈ N.feasibleActions x`. -/
theorem bellmanRHS_le_nlaPolicy [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    (hp : N.IsValidArrivalProb) (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) {u : ιProd → ℕ} (hu : u ∈ N.feasibleActions x) :
    N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x u ≤
      N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x (nlaPolicy N ψ φ V β t x) := by
  rw [bellmanRHS_discreteApproxValue_eq N ψ φ ξ V β t x hu,
    bellmanRHS_discreteApproxValue_eq N ψ φ ξ V β t x (nlaPolicy_mem_feasibleActions N ψ φ V β t x)]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_)
    (N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x 0)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ((N.isValidArrivalProb_iff.mp hp).1 t j)
  have ⟨hbin, hle⟩ := N.isFeasibleAction_iff.mp (N.mem_feasibleActions_iff.mp hu)
  rcases (NRMNetwork.isBinaryAction_iff.mp hbin) j with hj0 | hj1
  · rw [hj0, Nat.cast_zero, zero_mul]
    by_cases hcond :
        (∀ i, N.consumption i j ≤ x i) ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j
    · rw [(nlaPolicy_eq_one_iff N ψ φ V β t x j).mpr hcond, Nat.cast_one, one_mul]
      linarith [hcond.2]
    · rw [(nlaPolicy_eq_zero_iff N ψ φ V β t x j).mpr hcond, Nat.cast_zero, zero_mul]
  · have hcap : ∀ i, N.consumption i j ≤ x i := fun i ↦ by
      have hi := hle i j; rwa [hj1, one_mul] at hi
    by_cases hcost : nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j
    · rw [hj1, (nlaPolicy_eq_one_iff N ψ φ V β t x j).mpr ⟨hcap, hcost⟩]
    · have hnot : ¬ ((∀ i, N.consumption i j ≤ x i) ∧
          nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j) := fun hc ↦ hcost hc.2
      rw [hj1, Nat.cast_one, one_mul, (nlaPolicy_eq_zero_iff N ψ φ V β t x j).mpr hnot,
        Nat.cast_zero, zero_mul]
      linarith

/-- Under valid arrival probabilities, the maximum Bellman return over `N.feasibleActions x` for
`discreteApproxValue` is attained by `nlaPolicy`. -/
theorem sup'_bellmanRHS_discreteApproxValue_eq_nlaPolicy [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} (hp : N.IsValidArrivalProb)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) :
    (N.feasibleActions x).sup' (N.feasibleActions_nonempty x)
        (N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x) =
      N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x (nlaPolicy N ψ φ V β t x) :=
  le_antisymm
    (Finset.sup'_le (N.feasibleActions_nonempty x) _ fun _ hu ↦
      bellmanRHS_le_nlaPolicy hp ψ φ ξ V β t x hu)
    (Finset.le_sup' (N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x)
      (nlaPolicy_mem_feasibleActions N ψ φ V β t x))

/-- Under valid arrival probabilities, any `IsAPFeasible` approximation sandwiches the exact
initial optimal value `N.optValue 0 N.cap` between the policy-evaluated expected revenue of its
induced greedy policy `nlaPolicy` and the approximate upper bound `apObj`. -/
theorem policyValue_nlaPolicy_le_optValue_and_le_apObj [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} (hp : N.IsValidArrivalProb)
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    (hAP : IsAPFeasible N ψ φ ξ V β) :
    N.policyValue (nlaPolicy N ψ φ V β) 0 N.cap ≤ N.optValue 0 N.cap ∧
      N.optValue 0 N.cap ≤ apObj N ψ φ ξ V β :=
  ⟨N.policyValue_zero_cap_le_optValue hp fun s y _ ↦ isFeasibleAction_nlaPolicy N ψ φ V β s y,
    optValue_zero_cap_le_apObj_of_isAPFeasible hp hAP⟩

end GreedyPolicy

end Papers.arxiv_2502_16830
