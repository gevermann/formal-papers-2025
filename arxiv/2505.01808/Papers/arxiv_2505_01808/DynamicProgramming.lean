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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon Dynamic Programming and Bellman Optimality

This module formalizes finite-horizon finite-state Markov decision processes (MDPs), stochastic
and deterministic Markov policies, exact policy evaluation and path-measure integration, backward
induction via the Bellman optimality operator, the Bellman optimality theorem, deterministic
exogenous-transition collapse, and a concrete nontrivial 2-state 2-action 2-period witness.

## Main declarations

- **Finite-horizon MDP & Markov policies**:
  `DrayageProcurement.FiniteHorizonMDP`, `DrayageProcurement.StochasticPolicy`,
  `DrayageProcurement.DeterministicPolicy`, `DrayageProcurement.DeterministicPolicy.toStochastic`.
- **Policy evaluation & path-measure identities**:
  `DrayageProcurement.expectedNextValue`, `DrayageProcurement.policyStep`,
  `DrayageProcurement.policyValueRem`, `DrayageProcurement.policyValue`,
  `DrayageProcurement.detTrajectoryStates`, `DrayageProcurement.detTrajectoryValue`,
  `DrayageProcurement.detTrajectoryValue_eq_policyValue`,
  `DrayageProcurement.pathMeasureWeight`, `DrayageProcurement.trajectoryPayoff`,
  `DrayageProcurement.sum_pathMeasureWeight_eq_one`,
  `DrayageProcurement.sum_pathMeasureWeight_mul_trajectoryPayoff_eq_policyValue`.
- **Bellman operator, backward induction & Bellman optimality**:
  `DrayageProcurement.bellmanStep`, `DrayageProcurement.le_bellmanStep_iff`,
  `DrayageProcurement.bellmanStep_le_iff`, `DrayageProcurement.exists_argmax_bellmanStep`,
  `DrayageProcurement.bellmanStep_mono`, `DrayageProcurement.abs_bellmanStep_sub_le`,
  `DrayageProcurement.optimalValueRem`, `DrayageProcurement.optimalValue`,
  `DrayageProcurement.policyValueRem_le_optimalValueRem`,
  `DrayageProcurement.policyValue_le_optimalValue`, `DrayageProcurement.optimalPolicy`,
  `DrayageProcurement.policyValueRem_optimalPolicy`,
  `DrayageProcurement.policyValue_optimalPolicy`, `DrayageProcurement.IsTimeHomogeneous`,
  `DrayageProcurement.optimalValueRem_eq_iterate_bellmanStep`,
  `DrayageProcurement.optimalValue_eq_iterate_bellmanStep`.
- **Deterministic-transition exogenous collapse**:
  `DrayageProcurement.exogenousTransition`, `DrayageProcurement.exogenousTransition_nonneg`,
  `DrayageProcurement.exogenousTransition_sum_eq_one`,
  `DrayageProcurement.sum_mul_exogenousTransition_eq`.
- **Concrete 2-state 2-action 2-period witness**:
  `DrayageProcurement.twoPeriodMDP`, `DrayageProcurement.twoPeriodOptimalPolicy`,
  `DrayageProcurement.twoPeriodMDP_optimalValue_zero`,
  `DrayageProcurement.twoPeriodMDP_optimalValue_one`,
  `DrayageProcurement.policyValue_twoPeriodOptimalPolicy`,
  `DrayageProcurement.optimalPolicy_twoPeriodMDP_eq`,
  `DrayageProcurement.twoPeriodMDP_backdp2_shift_ne`.

## Source correspondence

Formalizes Section 3.2 (lines 287–298), Section 4.1 (`\label{sec:optops}`, lines 309, 328–334),
Section 4.1.1 (`\label{sec:dp}`, Eq. `\label{eq:dp}` and `\label{eq:dpiter}`, lines 337–345),
Section 4.1.2 (lines 360–366), and Section 4.1.3 (Eq. `\label{eq:backdp2}`, lines 394–406) of
`draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

In Section 4.1.3 (Eq. `\label{eq:backdp2}`, line 404, and analogously line 566), the backward
iteration for a time-homogeneous Bellman operator is written as $V_{\tau - t} = B^t(V_\tau)$
for $t = \tau, \dots, 1$. Relative to the boundary condition $V_{\tau+1}$ in `\label{eq:dp}` and
`\label{eq:dpiter}` (lines 341–342), both indices in `\label{eq:backdp2}` are shifted by $-1$:
starting at $V_\tau$ and iterating $\tau$ times would yield $V_0$ rather than $V_1$. The exact
unshifted identity proved here (`DrayageProcurement.optimalValueRem_eq_iterate_bellmanStep`) is
$V_{\tau + 1 - k} = B^k(V_{\tau + 1})$ for $0 \le k \le \tau$ (recovering $V_1 = B^\tau(V_{\tau+1})$
at $k = \tau$), and `DrayageProcurement.twoPeriodMDP_backdp2_shift_ne` exhibits the discrepancy on
`twoPeriodMDP`.
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### 1. Finite-horizon finite-state Markov decision process -/

/-- A finite-horizon, finite-state Markov decision process over `τ` decision stages with state
space `S`, action space `A`, nonempty finite feasible action sets `feasibleActions t s`,
row-stochastic transition kernels `transition t s a s'`, immediate costs `immediateCost t s a`,
terminal value `terminalValue`, and nonnegative discount factor `discount`. -/
@[ext]
structure FiniteHorizonMDP (S A : Type*) [Fintype S] (τ : ℕ) where
  /-- Feasible action finset at stage `t` and state `s`. -/
  feasibleActions : Fin τ → S → Finset A
  /-- Every state has at least one feasible action at each stage. -/
  feasibleActions_nonempty : ∀ t s, (feasibleActions t s).Nonempty
  /-- Transition probability `p_t(s' ∣ s, a)` from `s` under action `a` at stage `t`. -/
  transition : Fin τ → S → A → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  transition_nonneg : ∀ t s a s', 0 ≤ transition t s a s'
  /-- Transition probabilities sum to `1` over next states `s'`. -/
  transition_sum_eq_one : ∀ t s a, ∑ s' : S, transition t s a s' = 1
  /-- Immediate operational cost `C_t(s, a)`. -/
  immediateCost : Fin τ → S → A → ℝ
  /-- Terminal value `V_{τ+1}(s)` after the final stage. -/
  terminalValue : S → ℝ
  /-- Nonnegative discount factor `γ ≥ 0`. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor. -/
  discount_nonneg : 0 ≤ discount

section MDPBasics

variable {S A : Type*} [Fintype S] {τ : ℕ}

/-- Every transition probability in a `FiniteHorizonMDP` is at most `1`. -/
theorem FiniteHorizonMDP.transition_le_one (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (s : S) (a : A) (s' : S) : M.transition t s a s' ≤ 1 := by
  rw [← M.transition_sum_eq_one t s a]
  exact Finset.single_le_sum (fun x _ ↦ M.transition_nonneg t s a x) (Finset.mem_univ s')

/-- If `M.transition t s a s₀ = 1`, then every distinct next state `s' ≠ s₀` has transition
probability `0`. -/
theorem FiniteHorizonMDP.transition_eq_zero_of_ne_of_eq_one (M : FiniteHorizonMDP S A τ)
    {t : Fin τ} {s : S} {a : A} {s₀ s' : S} (h : M.transition t s a s₀ = 1) (hne : s' ≠ s₀) :
    M.transition t s a s' = 0 := by
  classical
  have hsum : ∑ x ∈ Finset.univ.erase s₀, M.transition t s a x = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ M.transition t s a x)
      (Finset.mem_univ s₀)
    rw [M.transition_sum_eq_one t s a, h] at hadd
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ M.transition_nonneg t s a x)] at hsum
  exact hsum s' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s'⟩)

/-! ### 2. Stochastic and deterministic Markov policies -/

/-- A randomized (stochastic) Markov policy specifying an action distribution
`prob t s : A → ℝ` supported on `M.feasibleActions t s` at each stage `t` and state `s`. -/
@[ext]
structure StochasticPolicy (M : FiniteHorizonMDP S A τ) where
  /-- Action selection probability `π_t(a ∣ s)`. -/
  prob : Fin τ → S → A → ℝ
  /-- Policy probabilities are nonnegative. -/
  prob_nonneg : ∀ t s a, 0 ≤ prob t s a
  /-- Feasible action probabilities sum to `1` at every stage and state. -/
  prob_sum_eq_one : ∀ t s, ∑ a ∈ M.feasibleActions t s, prob t s a = 1

/-- Every feasible action probability under a `StochasticPolicy` is at most `1`. -/
theorem StochasticPolicy.prob_le_one_of_mem {M : FiniteHorizonMDP S A τ}
    (π : StochasticPolicy M) {t : Fin τ} {s : S} {a : A}
    (ha : a ∈ M.feasibleActions t s) : π.prob t s a ≤ 1 := by
  rw [← π.prob_sum_eq_one t s]
  exact Finset.single_le_sum (fun b _ ↦ π.prob_nonneg t s b) ha

/-- A deterministic Markov policy choosing a single feasible action
`act t s ∈ M.feasibleActions t s` at each stage `t` and state `s`. -/
@[ext]
structure DeterministicPolicy (M : FiniteHorizonMDP S A τ) where
  /-- Chosen action at stage `t` and state `s`. -/
  act : Fin τ → S → A
  /-- Every chosen action is feasible. -/
  act_mem : ∀ t s, act t s ∈ M.feasibleActions t s

/-- Embed a `DeterministicPolicy` as a `StochasticPolicy` placing unit point mass on
`π.act t s`. -/
def DeterministicPolicy.toStochastic [DecidableEq A] {M : FiniteHorizonMDP S A τ}
    (π : DeterministicPolicy M) : StochasticPolicy M where
  prob t s a := if a = π.act t s then 1 else 0
  prob_nonneg t s a := by split_ifs <;> norm_num
  prob_sum_eq_one t s := by
    rw [Finset.sum_ite_eq']
    simp [π.act_mem t s]

@[simp]
theorem DeterministicPolicy.toStochastic_prob [DecidableEq A] {M : FiniteHorizonMDP S A τ}
    (π : DeterministicPolicy M) (t : Fin τ) (s : S) (a : A) :
    π.toStochastic.prob t s a = if a = π.act t s then 1 else 0 := rfl

/-! ### 3. Policy evaluation and path-measure identities -/

/-- Expected continuation value `E_{S_{t+1}} V(s, a) = ∑ s', V s' * M.transition t s a s'`. -/
def expectedNextValue (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) (a : A) : ℝ :=
  ∑ s' : S, V s' * M.transition t s a s'

theorem expectedNextValue_def (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) (a : A) :
    expectedNextValue M t V s a = ∑ s' : S, V s' * M.transition t s a s' := rfl

/-- Monotonicity of `expectedNextValue` in the continuation value function `V`. -/
theorem expectedNextValue_mono (M : FiniteHorizonMDP S A τ) (t : Fin τ) {V₁ V₂ : S → ℝ}
    (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) (a : A) :
    expectedNextValue M t V₁ s a ≤ expectedNextValue M t V₂ s a :=
  Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_right (hV s') (M.transition_nonneg t s a s')

@[simp]
theorem expectedNextValue_const (M : FiniteHorizonMDP S A τ) (t : Fin τ) (c : ℝ)
    (s : S) (a : A) :
    expectedNextValue M t (fun _ ↦ c) s a = c := by
  simp [expectedNextValue_def, ← Finset.mul_sum, M.transition_sum_eq_one]

/-- Collapse of `expectedNextValue` when transition mass `1` is concentrated on state `s₀`. -/
theorem expectedNextValue_eq_of_transition_eq_one (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (V : S → ℝ) {s : S} {a : A} {s₀ : S} (h : M.transition t s a s₀ = 1) :
    expectedNextValue M t V s a = V s₀ := by
  rw [expectedNextValue_def, Fintype.sum_eq_single s₀]
  · rw [h, mul_one]
  · intro s' hne
    rw [M.transition_eq_zero_of_ne_of_eq_one h hne, mul_zero]

/-- Sup-norm nonexpansiveness of `expectedNextValue`. -/
theorem abs_expectedNextValue_sub_le [Nonempty S] (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (V₁ V₂ : S → ℝ) (s : S) (a : A) :
    |expectedNextValue M t V₁ s a - expectedNextValue M t V₂ s a| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|) := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|)
  calc
    |expectedNextValue M t V₁ s a - expectedNextValue M t V₂ s a|
      = |∑ s' : S, (V₁ s' - V₂ s') * M.transition t s a s'| := by
        simp only [expectedNextValue_def, ← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ s' : S, |(V₁ s' - V₂ s') * M.transition t s a s'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, |V₁ s' - V₂ s'| * M.transition t s a s' := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (M.transition_nonneg t s a s')]
    _ ≤ ∑ s' : S, D * M.transition t s a s' := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun x ↦ |V₁ x - V₂ x|) (Finset.mem_univ s'))
          (M.transition_nonneg t s a s')
    _ = D := by
        rw [← Finset.mul_sum, M.transition_sum_eq_one, mul_one]

/-- One-step policy evaluation operator at stage `t` with continuation value `V`. -/
def policyStep (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) (t : Fin τ)
    (V : S → ℝ) (s : S) : ℝ :=
  ∑ a ∈ M.feasibleActions t s,
    π.prob t s a * (-M.immediateCost t s a + M.discount * expectedNextValue M t V s a)

theorem policyStep_def (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) (t : Fin τ)
    (V : S → ℝ) (s : S) :
    policyStep M π t V s =
      ∑ a ∈ M.feasibleActions t s,
        π.prob t s a * (-M.immediateCost t s a + M.discount * expectedNextValue M t V s a) :=
  rfl

@[simp]
theorem policyStep_toStochastic [DecidableEq A] {M : FiniteHorizonMDP S A τ}
    (π : DeterministicPolicy M) (t : Fin τ) (V : S → ℝ) (s : S) :
    policyStep M π.toStochastic t V s =
      -M.immediateCost t s (π.act t s) + M.discount * expectedNextValue M t V s (π.act t s) := by
  rw [policyStep_def, Finset.sum_eq_single (π.act t s)]
  · simp
  · intro a _ hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot (π.act_mem t s))

/-- Monotonicity of `policyStep` in the continuation value `V`. -/
theorem policyStep_mono (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) (t : Fin τ)
    {V₁ V₂ : S → ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    policyStep M π t V₁ s ≤ policyStep M π t V₂ s := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg t s a)
  linarith [mul_le_mul_of_nonneg_left (expectedNextValue_mono M t hV s a) M.discount_nonneg]

/-- Value function of stochastic policy `π` with `k` stages remaining (`k ≤ τ`). When `k = 0`,
returns `M.terminalValue s`; when `k + 1` stages remain, evaluates stage `τ - (k + 1)`. -/
def policyValueRem (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) :
    (k : ℕ) → k ≤ τ → S → ℝ
  | 0, _, s => M.terminalValue s
  | k + 1, hk, s =>
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    policyStep M π t (policyValueRem M π k (Nat.le_of_succ_le hk)) s

@[simp]
theorem policyValueRem_zero (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (hk : 0 ≤ τ) (s : S) :
    policyValueRem M π 0 hk s = M.terminalValue s := rfl

@[simp]
theorem policyValueRem_succ (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (k : ℕ) (hk : k + 1 ≤ τ) (s : S) :
    policyValueRem M π (k + 1) hk s =
      policyStep M π ⟨τ - (k + 1), by omega⟩
        (policyValueRem M π k (Nat.le_of_succ_le hk)) s := rfl

/-- Total expected policy value `V_1^π(s)` from the initial stage over the full horizon `τ`. -/
def policyValue (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) (s : S) : ℝ :=
  policyValueRem M π τ le_rfl s

theorem policyValue_def (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) (s : S) :
    policyValue M π s = policyValueRem M π τ le_rfl s := rfl

/-- State trajectory `i ↦ s_i` generated from initial state `s₁` by deterministic transition
map `nextState` and deterministic policy `π`. -/
def detTrajectoryStates {M : FiniteHorizonMDP S A τ} (nextState : Fin τ → S → A → S)
    (π : DeterministicPolicy M) (s₁ : S) : Fin (τ + 1) → S :=
  Fin.induction s₁ fun t prev ↦ nextState t prev (π.act t prev)

@[simp]
theorem detTrajectoryStates_zero {M : FiniteHorizonMDP S A τ} (nextState : Fin τ → S → A → S)
    (π : DeterministicPolicy M) (s₁ : S) :
    detTrajectoryStates nextState π s₁ 0 = s₁ :=
  Fin.induction_zero _ _

@[simp]
theorem detTrajectoryStates_succ {M : FiniteHorizonMDP S A τ} (nextState : Fin τ → S → A → S)
    (π : DeterministicPolicy M) (s₁ : S) (t : Fin τ) :
    detTrajectoryStates nextState π s₁ t.succ =
      nextState t (detTrajectoryStates nextState π s₁ t.castSucc)
        (π.act t (detTrajectoryStates nextState π s₁ t.castSucc)) :=
  Fin.induction_succ _ _ t

/-- Discounted cumulative negative cost plus discounted terminal value along the deterministic
trajectory generated by `nextState` and `π` from initial state `s₁`. -/
def detTrajectoryValue (M : FiniteHorizonMDP S A τ) (nextState : Fin τ → S → A → S)
    (π : DeterministicPolicy M) (s₁ : S) : ℝ :=
  (∑ t : Fin τ, M.discount ^ (t : ℕ) *
    (-M.immediateCost t (detTrajectoryStates nextState π s₁ t.castSucc)
      (π.act t (detTrajectoryStates nextState π s₁ t.castSucc)))) +
    M.discount ^ τ * M.terminalValue (detTrajectoryStates nextState π s₁ (Fin.last τ))

theorem detTrajectoryValue_def (M : FiniteHorizonMDP S A τ) (nextState : Fin τ → S → A → S)
    (π : DeterministicPolicy M) (s₁ : S) :
    detTrajectoryValue M nextState π s₁ =
      (∑ t : Fin τ, M.discount ^ (t : ℕ) *
        (-M.immediateCost t (detTrajectoryStates nextState π s₁ t.castSucc)
          (π.act t (detTrajectoryStates nextState π s₁ t.castSucc)))) +
        M.discount ^ τ * M.terminalValue (detTrajectoryStates nextState π s₁ (Fin.last τ)) :=
  rfl

private lemma detTrajectoryValue_rem_eq [DecidableEq A] (M : FiniteHorizonMDP S A τ)
    (nextState : Fin τ → S → A → S) (hdet : ∀ t s a, M.transition t s a (nextState t s a) = 1)
    (π : DeterministicPolicy M) (s₁ : S) :
    ∀ (k : ℕ) (hk : k ≤ τ),
      (∑ j : Fin k, M.discount ^ (j : ℕ) *
        (-M.immediateCost ⟨τ - k + j.val, by omega⟩
          (detTrajectoryStates nextState π s₁ ⟨τ - k + j.val, by omega⟩)
          (π.act ⟨τ - k + j.val, by omega⟩
            (detTrajectoryStates nextState π s₁ ⟨τ - k + j.val, by omega⟩)))) +
        M.discount ^ k * M.terminalValue (detTrajectoryStates nextState π s₁ (Fin.last τ)) =
      policyValueRem M π.toStochastic k hk
        (detTrajectoryStates nextState π s₁ ⟨τ - k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hlast : (⟨τ - 0, by omega⟩ : Fin (τ + 1)) = Fin.last τ := by ext; simp
    rw [hlast, policyValueRem_zero]
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    let traj := detTrajectoryStates nextState π s₁
    have hcast : (⟨τ - (k + 1), by omega⟩ : Fin (τ + 1)) = t.castSucc := rfl
    have ht0 : (⟨τ - (k + 1), by omega⟩ : Fin τ) = t := rfl
    have hsucc : (⟨τ - k, by omega⟩ : Fin (τ + 1)) = t.succ := by
      ext
      simp only [Fin.val_succ, t]
      omega
    have hsum :
        ∑ j : Fin (k + 1), M.discount ^ (j : ℕ) *
          (-M.immediateCost ⟨τ - (k + 1) + j.val, by omega⟩
            (traj ⟨τ - (k + 1) + j.val, by omega⟩)
            (π.act ⟨τ - (k + 1) + j.val, by omega⟩
              (traj ⟨τ - (k + 1) + j.val, by omega⟩))) =
        -M.immediateCost t (traj t.castSucc) (π.act t (traj t.castSucc)) +
          M.discount * ∑ j : Fin k, M.discount ^ (j : ℕ) *
            (-M.immediateCost ⟨τ - k + j.val, by omega⟩
              (traj ⟨τ - k + j.val, by omega⟩)
              (π.act ⟨τ - k + j.val, by omega⟩
                (traj ⟨τ - k + j.val, by omega⟩))) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · simp only [Fin.val_zero, Nat.add_zero, pow_zero, one_mul]; rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : τ - (k + 1) + (j.val + 1) = τ - k + j.val := by omega
        simp only [Fin.val_succ, pow_succ', hidx]
        ring
    have hexp : expectedNextValue M t (policyValueRem M π.toStochastic k hk')
        (traj t.castSucc) (π.act t (traj t.castSucc)) =
        policyValueRem M π.toStochastic k hk' (traj ⟨τ - k, by omega⟩) := by
      rw [expectedNextValue_eq_of_transition_eq_one M t _ (hdet t _ _)]
      rw [← detTrajectoryStates_succ nextState π s₁ t, ← hsucc]
    calc
      (∑ j : Fin (k + 1), M.discount ^ (j : ℕ) *
        (-M.immediateCost ⟨τ - (k + 1) + j.val, by omega⟩
          (traj ⟨τ - (k + 1) + j.val, by omega⟩)
          (π.act ⟨τ - (k + 1) + j.val, by omega⟩
            (traj ⟨τ - (k + 1) + j.val, by omega⟩)))) +
        M.discount ^ (k + 1) * M.terminalValue (traj (Fin.last τ))
        = -M.immediateCost t (traj t.castSucc) (π.act t (traj t.castSucc)) +
            M.discount * ((∑ j : Fin k, M.discount ^ (j : ℕ) *
              (-M.immediateCost ⟨τ - k + j.val, by omega⟩
                (traj ⟨τ - k + j.val, by omega⟩)
                (π.act ⟨τ - k + j.val, by omega⟩
                  (traj ⟨τ - k + j.val, by omega⟩)))) +
              M.discount ^ k * M.terminalValue (traj (Fin.last τ))) := by
            rw [hsum, pow_succ']
            ring
      _ = -M.immediateCost t (traj t.castSucc) (π.act t (traj t.castSucc)) +
            M.discount * policyValueRem M π.toStochastic k hk' (traj ⟨τ - k, by omega⟩) := by
            rw [ih hk']
      _ = policyValueRem M π.toStochastic (k + 1) hk (traj t.castSucc) := by
            rw [policyValueRem_succ, policyStep_toStochastic, hexp]

/-- Under deterministic transitions `nextState`, trajectory evaluation `detTrajectoryValue` equals
`policyValue M π.toStochastic s₁`. -/
theorem detTrajectoryValue_eq_policyValue [DecidableEq A] (M : FiniteHorizonMDP S A τ)
    (nextState : Fin τ → S → A → S) (hdet : ∀ t s a, M.transition t s a (nextState t s a) = 1)
    (π : DeterministicPolicy M) (s₁ : S) :
    detTrajectoryValue M nextState π s₁ = policyValue M π.toStochastic s₁ := by
  have h := detTrajectoryValue_rem_eq M nextState hdet π s₁ τ le_rfl
  have hzero : (⟨τ - τ, by omega⟩ : Fin (τ + 1)) = 0 := by ext; simp
  rw [hzero, detTrajectoryStates_zero] at h
  rw [policyValue_def, ← h, detTrajectoryValue_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Nat.sub_self, Nat.zero_add, Fin.eta]
  rfl

/-- Corollary of `detTrajectoryValue_eq_policyValue` when deterministic transitions are written as
Dirac indicators `if s' = nextState t s a then 1 else 0`. -/
theorem detTrajectoryValue_eq_policyValue_of_ite [DecidableEq S] [DecidableEq A]
    (M : FiniteHorizonMDP S A τ) (nextState : Fin τ → S → A → S)
    (hdet : ∀ t s a s', M.transition t s a s' = if s' = nextState t s a then 1 else 0)
    (π : DeterministicPolicy M) (s₁ : S) :
    detTrajectoryValue M nextState π s₁ = policyValue M π.toStochastic s₁ :=
  detTrajectoryValue_eq_policyValue M nextState (fun t s a ↦ by simp [hdet]) π s₁

/-- Path-measure probability weight `∏_t p_t(s_{t+1} ∣ s_t, a_t) π_t(a_t ∣ s_t)` along state-action
trajectory `(sPath, aPath)`. -/
def pathMeasureWeight (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (sPath : Fin (τ + 1) → S) (aPath : Fin τ → A) : ℝ :=
  ∏ t : Fin τ, M.transition t (sPath t.castSucc) (aPath t) (sPath t.succ) *
    π.prob t (sPath t.castSucc) (aPath t)

theorem pathMeasureWeight_def (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (sPath : Fin (τ + 1) → S) (aPath : Fin τ → A) :
    pathMeasureWeight M π sPath aPath =
      ∏ t : Fin τ, M.transition t (sPath t.castSucc) (aPath t) (sPath t.succ) *
        π.prob t (sPath t.castSucc) (aPath t) :=
  rfl

/-- Total discounted payoff along state-action trajectory `(sPath, aPath)`. -/
def trajectoryPayoff (M : FiniteHorizonMDP S A τ)
    (sPath : Fin (τ + 1) → S) (aPath : Fin τ → A) : ℝ :=
  (∑ t : Fin τ, M.discount ^ (t : ℕ) * (-M.immediateCost t (sPath t.castSucc) (aPath t))) +
    M.discount ^ τ * M.terminalValue (sPath (Fin.last τ))

theorem trajectoryPayoff_def (M : FiniteHorizonMDP S A τ)
    (sPath : Fin (τ + 1) → S) (aPath : Fin τ → A) :
    trajectoryPayoff M sPath aPath =
      (∑ t : Fin τ, M.discount ^ (t : ℕ) * (-M.immediateCost t (sPath t.castSucc) (aPath t))) +
        M.discount ^ τ * M.terminalValue (sPath (Fin.last τ)) :=
  rfl

private def remPathWeight (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (k : ℕ) (hk : k ≤ τ) (s : S) (sFuture : Fin k → S) (aPath : Fin k → A) : ℝ :=
  let sPath : Fin (k + 1) → S := Fin.cons s sFuture
  ∏ i : Fin k,
    M.transition ⟨τ - k + i.val, by omega⟩ (sPath i.castSucc) (aPath i) (sPath i.succ) *
      π.prob ⟨τ - k + i.val, by omega⟩ (sPath i.castSucc) (aPath i)

private def remPathPayoff (M : FiniteHorizonMDP S A τ)
    (k : ℕ) (hk : k ≤ τ) (s : S) (sFuture : Fin k → S) (aPath : Fin k → A) : ℝ :=
  let sPath : Fin (k + 1) → S := Fin.cons s sFuture
  (∑ i : Fin k, M.discount ^ (i : ℕ) *
    (-M.immediateCost ⟨τ - k + i.val, by omega⟩ (sPath i.castSucc) (aPath i))) +
    M.discount ^ k * M.terminalValue (sPath (Fin.last k))

private def remFeasibleActions (M : FiniteHorizonMDP S A τ)
    (k : ℕ) (hk : k ≤ τ) (s : S) (sFuture : Fin k → S) : Finset (Fin k → A) :=
  let sPath : Fin (k + 1) → S := Fin.cons s sFuture
  Fintype.piFinset fun i : Fin k ↦
    M.feasibleActions ⟨τ - k + i.val, by omega⟩ (sPath i.castSucc)

private lemma sum_piFinset_fin_succ {α : Type*} {k : ℕ} (t : Fin (k + 1) → Finset α)
    (f : (Fin (k + 1) → α) → ℝ) :
    ∑ g ∈ Fintype.piFinset t, f g =
      ∑ a₀ ∈ t 0, ∑ g' ∈ Fintype.piFinset (t ∘ Fin.succ), f (Fin.cons a₀ g') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)) ?_ ?_
  · intro p
    simp only [Finset.mem_product, Fintype.mem_piFinset, Fin.consEquiv_apply, Function.comp_apply]
    constructor
    · rintro ⟨hp0, hps⟩ i
      cases i using Fin.cases with
      | zero => exact hp0
      | succ j => exact hps j
    · intro hp
      exact ⟨by simpa using hp 0, fun j ↦ by simpa using hp j.succ⟩
  · intro p _
    rfl

private lemma sum_fin_succ_fun {α : Type*} [Fintype α] {k : ℕ} (f : (Fin (k + 1) → α) → ℝ) :
    ∑ g : Fin (k + 1) → α, f g = ∑ a₀ : α, ∑ g' : Fin k → α, f (Fin.cons a₀ g') := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)) _ _ fun _ ↦ rfl

private lemma remPathWeight_succ (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (k : ℕ) (hk : k + 1 ≤ τ) (s s' : S) (sTail : Fin k → S) (a₀ : A) (aTail : Fin k → A) :
    remPathWeight M π (k + 1) hk s (Fin.cons s' sTail) (Fin.cons a₀ aTail) =
      (M.transition ⟨τ - (k + 1), by omega⟩ s a₀ s' *
        π.prob ⟨τ - (k + 1), by omega⟩ s a₀) *
      remPathWeight M π k (Nat.le_of_succ_le hk) s' sTail aTail := by
  rw [remPathWeight, Fin.prod_univ_succ, remPathWeight]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hidx : τ - (k + 1) + (j.val + 1) = τ - k + j.val := by omega
  simp only [Fin.val_succ, hidx, Fin.castSucc_succ, Fin.cons_succ]

private lemma remPathPayoff_succ (M : FiniteHorizonMDP S A τ)
    (k : ℕ) (hk : k + 1 ≤ τ) (s s' : S) (sTail : Fin k → S) (a₀ : A) (aTail : Fin k → A) :
    remPathPayoff M (k + 1) hk s (Fin.cons s' sTail) (Fin.cons a₀ aTail) =
      -M.immediateCost ⟨τ - (k + 1), by omega⟩ s a₀ +
        M.discount * remPathPayoff M k (Nat.le_of_succ_le hk) s' sTail aTail := by
  rw [remPathPayoff, Fin.sum_univ_succ]
  have hsum :
      ∑ j : Fin k, M.discount ^ (j.succ : ℕ) *
        (-M.immediateCost ⟨τ - (k + 1) + j.succ.val, by omega⟩
          ((Fin.cons s (Fin.cons s' sTail) : Fin (k + 2) → S) j.succ.castSucc)
          ((Fin.cons a₀ aTail : Fin (k + 1) → A) j.succ)) =
      M.discount * ∑ j : Fin k, M.discount ^ (j : ℕ) *
        (-M.immediateCost ⟨τ - k + j.val, by omega⟩
          ((Fin.cons s' sTail : Fin (k + 1) → S) j.castSucc) (aTail j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : τ - (k + 1) + (j.val + 1) = τ - k + j.val := by omega
    simp only [Fin.val_succ, pow_succ', hidx, Fin.castSucc_succ, Fin.cons_succ]
    ring
  have hlast : (Fin.cons s (Fin.cons s' sTail) : Fin (k + 2) → S) (Fin.last (k + 1)) =
      (Fin.cons s' sTail : Fin (k + 1) → S) (Fin.last k) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  simp only [Fin.val_zero, Nat.add_zero, pow_zero, one_mul, Fin.castSucc_zero, Fin.cons_zero]
  rw [hsum, hlast, remPathPayoff, pow_succ']
  ring

private lemma remFeasibleActions_cons (M : FiniteHorizonMDP S A τ)
    (k : ℕ) (hk : k + 1 ≤ τ) (s s' : S) (sTail : Fin k → S) :
    (fun i : Fin (k + 1) ↦
      M.feasibleActions ⟨τ - (k + 1) + i.val, by omega⟩
        ((Fin.cons s (Fin.cons s' sTail) : Fin (k + 2) → S) i.castSucc)) ∘ Fin.succ =
    (fun j : Fin k ↦
      M.feasibleActions ⟨τ - k + j.val, by omega⟩
        ((Fin.cons s' sTail : Fin (k + 1) → S) j.castSucc)) := by
  ext j a
  have hidx : τ - (k + 1) + (j.val + 1) = τ - k + j.val := by omega
  simp only [Function.comp_apply, Fin.val_succ, hidx, Fin.castSucc_succ, Fin.cons_succ]

private lemma sum_remPathWeight_eq_one (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M) :
    ∀ (k : ℕ) (hk : k ≤ τ) (s : S),
      ∑ sFuture : Fin k → S, ∑ aPath ∈ remFeasibleActions M k hk s sFuture,
        remPathWeight M π k hk s sFuture aPath = 1 := by
  intro k
  induction k with
  | zero =>
    intro hk s
    simp [remFeasibleActions, remPathWeight]
  | succ k ih =>
    intro hk s
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    rw [sum_fin_succ_fun]
    calc
      ∑ s' : S, ∑ sTail : Fin k → S,
          ∑ aPath ∈ remFeasibleActions M (k + 1) hk s (Fin.cons s' sTail),
            remPathWeight M π (k + 1) hk s (Fin.cons s' sTail) aPath
        = ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
            ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
              (M.transition t s a₀ s' * π.prob t s a₀) *
                remPathWeight M π k hk' s' sTail aTail := by
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun sTail _ ↦ ?_
          rw [remFeasibleActions, sum_piFinset_fin_succ]
          have h0 : (⟨τ - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ : Fin τ) = t := by
            ext; simp [t]
          simp only [Fin.castSucc_zero, Fin.cons_zero, h0]
          rw [remFeasibleActions_cons M k hk s s' sTail]
          refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun aTail _ ↦ ?_
          exact remPathWeight_succ M π k hk s s' sTail a₀ aTail
      _ = ∑ s' : S, ∑ a₀ ∈ M.feasibleActions t s,
            (M.transition t s a₀ s' * π.prob t s a₀) *
              (∑ sTail : Fin k → S, ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
                remPathWeight M π k hk' s' sTail aTail) := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sTail _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ a₀ ∈ M.feasibleActions t s, π.prob t s a₀ * ∑ s' : S, M.transition t s a₀ s' := by
          simp_rw [ih hk', mul_one]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          ring
      _ = 1 := by
          simp [M.transition_sum_eq_one, π.prob_sum_eq_one]

private lemma sum_remPathWeight_mul_remPathPayoff (M : FiniteHorizonMDP S A τ)
    (π : StochasticPolicy M) :
    ∀ (k : ℕ) (hk : k ≤ τ) (s : S),
      ∑ sFuture : Fin k → S, ∑ aPath ∈ remFeasibleActions M k hk s sFuture,
        remPathWeight M π k hk s sFuture aPath * remPathPayoff M k hk s sFuture aPath =
      policyValueRem M π k hk s := by
  intro k
  induction k with
  | zero =>
    intro hk s
    simp [remFeasibleActions, remPathWeight, remPathPayoff]
  | succ k ih =>
    intro hk s
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    rw [sum_fin_succ_fun, policyValueRem_succ, policyStep_def]
    have hsplit :
        ∑ s' : S, ∑ sTail : Fin k → S,
          ∑ aPath ∈ remFeasibleActions M (k + 1) hk s (Fin.cons s' sTail),
            remPathWeight M π (k + 1) hk s (Fin.cons s' sTail) aPath *
              remPathPayoff M (k + 1) hk s (Fin.cons s' sTail) aPath =
        ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
          ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
            (M.transition t s a₀ s' * π.prob t s a₀) *
              remPathWeight M π k hk' s' sTail aTail *
              (-M.immediateCost t s a₀ + M.discount * remPathPayoff M k hk' s' sTail aTail) := by
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun sTail _ ↦ ?_
      rw [remFeasibleActions, sum_piFinset_fin_succ]
      have h0 : (⟨τ - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ : Fin τ) = t := by
        ext; simp [t]
      simp only [Fin.castSucc_zero, Fin.cons_zero, h0]
      rw [remFeasibleActions_cons M k hk s s' sTail]
      refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun aTail _ ↦ ?_
      rw [remPathWeight_succ, remPathPayoff_succ]
    rw [hsplit]
    have hterm1 :
        ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
          ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
            (M.transition t s a₀ s' * π.prob t s a₀) *
              remPathWeight M π k hk' s' sTail aTail * (-M.immediateCost t s a₀) =
        ∑ a₀ ∈ M.feasibleActions t s, π.prob t s a₀ * (-M.immediateCost t s a₀) := by
      calc
        ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
            ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
              (M.transition t s a₀ s' * π.prob t s a₀) *
                remPathWeight M π k hk' s' sTail aTail * (-M.immediateCost t s a₀)
          = ∑ s' : S, ∑ a₀ ∈ M.feasibleActions t s,
              (M.transition t s a₀ s' * π.prob t s a₀ * (-M.immediateCost t s a₀)) *
                (∑ sTail : Fin k → S, ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
                  remPathWeight M π k hk' s' sTail aTail) := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sTail _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun aTail _ ↦ ?_
            ring
        _ = ∑ a₀ ∈ M.feasibleActions t s,
              (π.prob t s a₀ * (-M.immediateCost t s a₀)) *
                ∑ s' : S, M.transition t s a₀ s' := by
            simp_rw [sum_remPathWeight_eq_one M π k hk', mul_one]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            ring
        _ = ∑ a₀ ∈ M.feasibleActions t s, π.prob t s a₀ * (-M.immediateCost t s a₀) := by
            simp [M.transition_sum_eq_one]
    have hterm2 :
        ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
          ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
            (M.transition t s a₀ s' * π.prob t s a₀) *
              remPathWeight M π k hk' s' sTail aTail *
                (M.discount * remPathPayoff M k hk' s' sTail aTail) =
        ∑ a₀ ∈ M.feasibleActions t s,
          π.prob t s a₀ * (M.discount * expectedNextValue M t (policyValueRem M π k hk') s a₀) := by
      calc
        ∑ s' : S, ∑ sTail : Fin k → S, ∑ a₀ ∈ M.feasibleActions t s,
            ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
              (M.transition t s a₀ s' * π.prob t s a₀) *
                remPathWeight M π k hk' s' sTail aTail *
                  (M.discount * remPathPayoff M k hk' s' sTail aTail)
          = ∑ s' : S, ∑ a₀ ∈ M.feasibleActions t s,
              (M.transition t s a₀ s' * π.prob t s a₀ * M.discount) *
                (∑ sTail : Fin k → S, ∑ aTail ∈ remFeasibleActions M k hk' s' sTail,
                  remPathWeight M π k hk' s' sTail aTail *
                    remPathPayoff M k hk' s' sTail aTail) := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sTail _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun aTail _ ↦ ?_
            ring
        _ = ∑ a₀ ∈ M.feasibleActions t s,
              π.prob t s a₀ *
                (M.discount * ∑ s' : S, policyValueRem M π k hk' s' * M.transition t s a₀ s') := by
            simp_rw [ih hk']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            ring
        _ = ∑ a₀ ∈ M.feasibleActions t s,
              π.prob t s a₀ *
                (M.discount * expectedNextValue M t (policyValueRem M π k hk') s a₀) := rfl
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]

/-- The path-measure weights `∏_t p_t(s_{t+1} ∣ s_t, a_t) π_t(a_t ∣ s_t)` sum to `1` over all
future state trajectories and feasible action trajectories starting at `s₁`. -/
theorem sum_pathMeasureWeight_eq_one (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (s₁ : S) :
    ∑ sFuture : Fin τ → S,
      ∑ aPath ∈ Fintype.piFinset
          (fun t : Fin τ ↦
            M.feasibleActions t ((Fin.cons s₁ sFuture : Fin (τ + 1) → S) t.castSucc)),
        pathMeasureWeight M π (Fin.cons s₁ sFuture) aPath = 1 := by
  have h := sum_remPathWeight_eq_one M π τ le_rfl s₁
  rw [← h]
  refine Finset.sum_congr rfl fun sFuture _ ↦ ?_
  have hact :
      Fintype.piFinset
          (fun t : Fin τ ↦
            M.feasibleActions t ((Fin.cons s₁ sFuture : Fin (τ + 1) → S) t.castSucc)) =
        remFeasibleActions M τ le_rfl s₁ sFuture := by
    rw [remFeasibleActions]
    congr 1
    ext t a
    simp only [Nat.sub_self, Nat.zero_add, Fin.eta]
  rw [hact]
  refine Finset.sum_congr rfl fun aPath _ ↦ ?_
  rw [pathMeasureWeight, remPathWeight]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [Nat.sub_self, Nat.zero_add, Fin.eta]

/-- Path-measure integration formula: summing `pathMeasureWeight * trajectoryPayoff` over all
future state trajectories and feasible action trajectories starting at `s₁` equals
`policyValue M π s₁`. -/
theorem sum_pathMeasureWeight_mul_trajectoryPayoff_eq_policyValue (M : FiniteHorizonMDP S A τ)
    (π : StochasticPolicy M) (s₁ : S) :
    ∑ sFuture : Fin τ → S,
      ∑ aPath ∈ Fintype.piFinset
          (fun t : Fin τ ↦
            M.feasibleActions t ((Fin.cons s₁ sFuture : Fin (τ + 1) → S) t.castSucc)),
        pathMeasureWeight M π (Fin.cons s₁ sFuture) aPath *
          trajectoryPayoff M (Fin.cons s₁ sFuture) aPath =
      policyValue M π s₁ := by
  have h := sum_remPathWeight_mul_remPathPayoff M π τ le_rfl s₁
  rw [policyValue_def, ← h]
  refine Finset.sum_congr rfl fun sFuture _ ↦ ?_
  have hact :
      Fintype.piFinset
          (fun t : Fin τ ↦
            M.feasibleActions t ((Fin.cons s₁ sFuture : Fin (τ + 1) → S) t.castSucc)) =
        remFeasibleActions M τ le_rfl s₁ sFuture := by
    rw [remFeasibleActions]
    congr 1
    ext t a
    simp only [Nat.sub_self, Nat.zero_add, Fin.eta]
  rw [hact]
  refine Finset.sum_congr rfl fun aPath _ ↦ ?_
  congr 1
  · rw [pathMeasureWeight, remPathWeight]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Nat.sub_self, Nat.zero_add, Fin.eta]
  · rw [trajectoryPayoff, remPathPayoff]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Nat.sub_self, Nat.zero_add, Fin.eta]

/-! ### 4. Bellman optimality operator, backward induction, and optimality theorem -/

/-- One-step Bellman optimality operator `B_t(V)(s) = max_{a ∈ A_t(s)} {-C_t(s, a) + γ E[V]}`. -/
noncomputable def bellmanStep (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) : ℝ :=
  (M.feasibleActions t s).sup' (M.feasibleActions_nonempty t s)
    (fun a ↦ -M.immediateCost t s a + M.discount * expectedNextValue M t V s a)

theorem bellmanStep_def (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ) (s : S) :
    bellmanStep M t V s =
      (M.feasibleActions t s).sup' (M.feasibleActions_nonempty t s)
        (fun a ↦ -M.immediateCost t s a + M.discount * expectedNextValue M t V s a) :=
  rfl

/-- Characterization of `r ≤ bellmanStep M t V s` by existence of a feasible action achieving
at least `r`. -/
theorem le_bellmanStep_iff (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) (r : ℝ) :
    r ≤ bellmanStep M t V s ↔
      ∃ a ∈ M.feasibleActions t s,
        r ≤ -M.immediateCost t s a + M.discount * expectedNextValue M t V s a := by
  rw [bellmanStep_def, Finset.le_sup'_iff]

/-- Characterization of `bellmanStep M t V s ≤ r` by pointwise upper bounds over all feasible
actions. -/
theorem bellmanStep_le_iff (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) (r : ℝ) :
    bellmanStep M t V s ≤ r ↔
      ∀ a ∈ M.feasibleActions t s,
        -M.immediateCost t s a + M.discount * expectedNextValue M t V s a ≤ r := by
  rw [bellmanStep_def, Finset.sup'_le_iff]

/-- Attainment of the maximum in `bellmanStep` by a feasible action in `M.feasibleActions t s`. -/
theorem exists_argmax_bellmanStep (M : FiniteHorizonMDP S A τ) (t : Fin τ) (V : S → ℝ)
    (s : S) :
    ∃ a ∈ M.feasibleActions t s,
      bellmanStep M t V s =
        -M.immediateCost t s a + M.discount * expectedNextValue M t V s a :=
  Finset.exists_mem_eq_sup' (M.feasibleActions_nonempty t s)
    (fun a ↦ -M.immediateCost t s a + M.discount * expectedNextValue M t V s a)

/-- Pointwise monotonicity of `bellmanStep` in the continuation value `V`. -/
theorem bellmanStep_mono (M : FiniteHorizonMDP S A τ) (t : Fin τ) {V₁ V₂ : S → ℝ}
    (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    bellmanStep M t V₁ s ≤ bellmanStep M t V₂ s := by
  rw [bellmanStep_le_iff]
  intro a ha
  rw [le_bellmanStep_iff]
  refine ⟨a, ha, ?_⟩
  linarith [mul_le_mul_of_nonneg_left (expectedNextValue_mono M t hV s a) M.discount_nonneg]

/-- Sup-norm Lipschitz / contraction bound for `bellmanStep`:
`|bellmanStep M t V₁ s - bellmanStep M t V₂ s| ≤ M.discount * sup_{s'} |V₁ s' - V₂ s'|`. -/
theorem abs_bellmanStep_sub_le [Nonempty S] (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (V₁ V₂ : S → ℝ) (s : S) :
    |bellmanStep M t V₁ s - bellmanStep M t V₂ s| ≤
      M.discount * Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|) := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|)
  have hstep : ∀ U₁ U₂ : S → ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |U₁ s' - U₂ s'|) = D →
      bellmanStep M t U₁ s ≤ bellmanStep M t U₂ s + M.discount * D := by
    intro U₁ U₂ hD
    rw [bellmanStep_le_iff]
    intro a ha
    have haU₂ :
        -M.immediateCost t s a + M.discount * expectedNextValue M t U₂ s a ≤
          bellmanStep M t U₂ s :=
      (le_bellmanStep_iff M t U₂ s _).mpr ⟨a, ha, le_rfl⟩
    have hexp : expectedNextValue M t U₁ s a - expectedNextValue M t U₂ s a ≤ D := by
      have habs := abs_expectedNextValue_sub_le M t U₁ U₂ s a
      rw [hD] at habs
      exact (abs_le.mp habs).2
    have hmul := mul_le_mul_of_nonneg_left hexp M.discount_nonneg
    linarith
  have hsym : Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₂ s' - V₁ s'|) = D := by
    congr 1
    ext s'
    exact abs_sub_comm (V₂ s') (V₁ s')
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [hstep V₁ V₂ rfl]
  · linarith [hstep V₂ V₁ hsym]

/-- Every stochastic policy's one-step value is bounded above by `bellmanStep`. -/
theorem policyStep_le_bellmanStep (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (t : Fin τ) (V : S → ℝ) (s : S) :
    policyStep M π t V s ≤ bellmanStep M t V s := by
  calc
    policyStep M π t V s
      ≤ ∑ a ∈ M.feasibleActions t s, π.prob t s a * bellmanStep M t V s := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg t s a)
        exact (le_bellmanStep_iff M t V s _).mpr ⟨a, ha, le_rfl⟩
    _ = bellmanStep M t V s := by
        rw [← Finset.sum_mul, π.prob_sum_eq_one, one_mul]

/-- Optimal value function computed by backward induction with `k` stages remaining (`k ≤ τ`). -/
noncomputable def optimalValueRem (M : FiniteHorizonMDP S A τ) : (k : ℕ) → k ≤ τ → S → ℝ
  | 0, _, s => M.terminalValue s
  | k + 1, hk, s =>
    bellmanStep M ⟨τ - (k + 1), by omega⟩
      (optimalValueRem M k (Nat.le_of_succ_le hk)) s

@[simp]
theorem optimalValueRem_zero (M : FiniteHorizonMDP S A τ) (hk : 0 ≤ τ) (s : S) :
    optimalValueRem M 0 hk s = M.terminalValue s := rfl

@[simp]
theorem optimalValueRem_succ (M : FiniteHorizonMDP S A τ) (k : ℕ) (hk : k + 1 ≤ τ) (s : S) :
    optimalValueRem M (k + 1) hk s =
      bellmanStep M ⟨τ - (k + 1), by omega⟩
        (optimalValueRem M k (Nat.le_of_succ_le hk)) s := rfl

/-- Optimal initial-stage value function `V_1^*(s)` over the full horizon `τ`. -/
noncomputable def optimalValue (M : FiniteHorizonMDP S A τ) (s : S) : ℝ :=
  optimalValueRem M τ le_rfl s

theorem optimalValue_def (M : FiniteHorizonMDP S A τ) (s : S) :
    optimalValue M s = optimalValueRem M τ le_rfl s := rfl

/-- Upper bound: no stochastic policy achieves a higher `k`-step-remaining value than
`optimalValueRem`. -/
theorem policyValueRem_le_optimalValueRem (M : FiniteHorizonMDP S A τ)
    (π : StochasticPolicy M) :
    ∀ (k : ℕ) (hk : k ≤ τ) (s : S),
      policyValueRem M π k hk s ≤ optimalValueRem M k hk s := by
  intro k
  induction k with
  | zero =>
    intro hk s
    simp
  | succ k ih =>
    intro hk s
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    rw [policyValueRem_succ, optimalValueRem_succ]
    calc
      policyStep M π t (policyValueRem M π k hk') s
        ≤ policyStep M π t (optimalValueRem M k hk') s :=
          policyStep_mono M π t (ih hk') s
      _ ≤ bellmanStep M t (optimalValueRem M k hk') s :=
          policyStep_le_bellmanStep M π t (optimalValueRem M k hk') s

/-- Upper bound: for every stochastic policy `π` and initial state `s`,
`policyValue M π s ≤ optimalValue M s`. -/
theorem policyValue_le_optimalValue (M : FiniteHorizonMDP S A τ) (π : StochasticPolicy M)
    (s : S) :
    policyValue M π s ≤ optimalValue M s :=
  policyValueRem_le_optimalValueRem M π τ le_rfl s

/-- An optimal deterministic Markov policy constructed by greedy argmax selection against the
backward-induction value functions `optimalValueRem`. -/
noncomputable def optimalPolicy (M : FiniteHorizonMDP S A τ) : DeterministicPolicy M where
  act t s := Classical.choose
    (exists_argmax_bellmanStep M t (optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _)) s)
  act_mem t s := (Classical.choose_spec
    (exists_argmax_bellmanStep M t (optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _)) s)).1

/-- Bellman greedy optimality specification of `(optimalPolicy M).act t s`. -/
theorem optimalPolicy_spec (M : FiniteHorizonMDP S A τ) (t : Fin τ) (s : S) :
    bellmanStep M t (optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _)) s =
      -M.immediateCost t s ((optimalPolicy M).act t s) +
        M.discount * expectedNextValue M t
          (optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _)) s
          ((optimalPolicy M).act t s) :=
  (Classical.choose_spec
    (exists_argmax_bellmanStep M t (optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _)) s)).2

private lemma optimalValueRem_congr (M : FiniteHorizonMDP S A τ) {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (hk₁ : k₁ ≤ τ) (hk₂ : k₂ ≤ τ) :
    optimalValueRem M k₁ hk₁ = optimalValueRem M k₂ hk₂ := by
  subst h
  rfl

/-- Bellman optimality (remaining-horizon form): `optimalPolicy M` attains `optimalValueRem M k`
for every `k ≤ τ` and state `s`. -/
theorem policyValueRem_optimalPolicy [DecidableEq A] (M : FiniteHorizonMDP S A τ) :
    ∀ (k : ℕ) (hk : k ≤ τ) (s : S),
      policyValueRem M (optimalPolicy M).toStochastic k hk s = optimalValueRem M k hk s := by
  intro k
  induction k with
  | zero =>
    intro hk s
    simp
  | succ k ih =>
    intro hk s
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    let t : Fin τ := ⟨τ - (k + 1), by omega⟩
    have hrem : τ - (t.val + 1) = k := by
      simp only [t]
      omega
    have hremFun :
        optimalValueRem M (τ - (t.val + 1)) (Nat.sub_le _ _) =
          optimalValueRem M k hk' :=
      optimalValueRem_congr M hrem (Nat.sub_le _ _) hk'
    rw [policyValueRem_succ, optimalValueRem_succ, policyStep_toStochastic]
    have hV : policyValueRem M (optimalPolicy M).toStochastic k hk' =
        optimalValueRem M k hk' := funext fun s' ↦ ih hk' s'
    rw [hV]
    have hspec := optimalPolicy_spec M t s
    rw [hremFun] at hspec
    exact hspec.symm

/-- Bellman optimality theorem: `optimalPolicy M` attains `optimalValue M s` at every state `s`. -/
theorem policyValue_optimalPolicy [DecidableEq A] (M : FiniteHorizonMDP S A τ) (s : S) :
    policyValue M (optimalPolicy M).toStochastic s = optimalValue M s :=
  policyValueRem_optimalPolicy M τ le_rfl s

/-- Optimality of `optimalPolicy M` over the entire class of stochastic policies. -/
theorem optimalPolicy_is_optimal [DecidableEq A] (M : FiniteHorizonMDP S A τ)
    (π : StochasticPolicy M) (s : S) :
    policyValue M π s ≤ policyValue M (optimalPolicy M).toStochastic s := by
  rw [policyValue_optimalPolicy]
  exact policyValue_le_optimalValue M π s

/-- A finite-horizon MDP is time-homogeneous if its feasible action sets, immediate costs, and
transition probabilities do not vary across decision stages. -/
def IsTimeHomogeneous (M : FiniteHorizonMDP S A τ) : Prop :=
  ∀ t₁ t₂ : Fin τ,
    M.feasibleActions t₁ = M.feasibleActions t₂ ∧
      M.immediateCost t₁ = M.immediateCost t₂ ∧
      M.transition t₁ = M.transition t₂

theorem isTimeHomogeneous_def (M : FiniteHorizonMDP S A τ) :
    IsTimeHomogeneous M =
      (∀ t₁ t₂ : Fin τ,
        M.feasibleActions t₁ = M.feasibleActions t₂ ∧
          M.immediateCost t₁ = M.immediateCost t₂ ∧
          M.transition t₁ = M.transition t₂) :=
  rfl

@[simp, grind =]
theorem isTimeHomogeneous_iff {M : FiniteHorizonMDP S A τ} :
    IsTimeHomogeneous M ↔
      ∀ t₁ t₂ : Fin τ,
        M.feasibleActions t₁ = M.feasibleActions t₂ ∧
          M.immediateCost t₁ = M.immediateCost t₂ ∧
          M.transition t₁ = M.transition t₂ :=
  Iff.rfl

/-- Under time-homogeneity, `bellmanStep M t₁` and `bellmanStep M t₂` coincide. -/
theorem bellmanStep_eq_of_isTimeHomogeneous {M : FiniteHorizonMDP S A τ}
    (hM : IsTimeHomogeneous M) (t₁ t₂ : Fin τ) (V : S → ℝ) :
    bellmanStep M t₁ V = bellmanStep M t₂ V := by
  obtain ⟨hA, hC, hP⟩ := hM t₁ t₂
  ext s
  simp only [bellmanStep_def, expectedNextValue_def]
  congr 1
  · exact congrFun hA s
  · ext a
    simp [hC, hP]

/-- Time-homogeneous Bellman iteration (unshifted index form $V_{\tau + 1 - k} = B^k(V_{\tau + 1})$
fixing the index shift in `\label{eq:backdp2}`): for any stage `t₀ : Fin τ` and `k ≤ τ`,
`optimalValueRem M k hk = (bellmanStep M t₀)^[k] M.terminalValue`. -/
theorem optimalValueRem_eq_iterate_bellmanStep {M : FiniteHorizonMDP S A τ}
    (hM : IsTimeHomogeneous M) (t₀ : Fin τ) :
    ∀ (k : ℕ) (hk : k ≤ τ),
      optimalValueRem M k hk = (bellmanStep M t₀)^[k] M.terminalValue := by
  intro k
  induction k with
  | zero =>
    intro hk
    ext s
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    have hfun : optimalValueRem M (k + 1) hk =
        bellmanStep M ⟨τ - (k + 1), by omega⟩ (optimalValueRem M k hk') := rfl
    rw [hfun, bellmanStep_eq_of_isTimeHomogeneous hM _ t₀, ih hk',
      Function.iterate_succ_apply']

/-- Full-horizon time-homogeneous Bellman iteration: `optimalValue M = B^τ(V_{τ+1})`. -/
theorem optimalValue_eq_iterate_bellmanStep {M : FiniteHorizonMDP S A τ}
    (hM : IsTimeHomogeneous M) (t₀ : Fin τ) :
    optimalValue M = (bellmanStep M t₀)^[τ] M.terminalValue :=
  optimalValueRem_eq_iterate_bellmanStep hM t₀ τ le_rfl

end MDPBasics

/-! ### 5. Deterministic-transition exogenous collapse -/

section ExogenousTransition

variable {S A Z : Type*}

/-- State transition kernel induced by a deterministic state dynamics map `f : S → A → Z → S`
and exogenous distribution `pZ : Z → ℝ`: `p(s' ∣ s, a) = ∑ z, 𝟙_{s' = f s a z} * pZ z`. -/
def exogenousTransition [Fintype Z] [DecidableEq S] (f : S → A → Z → S) (pZ : Z → ℝ)
    (s : S) (a : A) (s' : S) : ℝ :=
  ∑ z : Z, (if s' = f s a z then 1 else 0) * pZ z

theorem exogenousTransition_def [Fintype Z] [DecidableEq S] (f : S → A → Z → S) (pZ : Z → ℝ)
    (s : S) (a : A) (s' : S) :
    exogenousTransition f pZ s a s' = ∑ z : Z, (if s' = f s a z then 1 else 0) * pZ z := rfl

/-- Nonnegativity of `exogenousTransition` when `pZ` is pointwise nonnegative. -/
theorem exogenousTransition_nonneg [Fintype Z] [DecidableEq S] (f : S → A → Z → S)
    {pZ : Z → ℝ} (hpZ : ∀ z, 0 ≤ pZ z) (s : S) (a : A) (s' : S) :
    0 ≤ exogenousTransition f pZ s a s' :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hpZ z)

/-- Unit total mass of `exogenousTransition` over next states `s' : S` when `∑ z, pZ z = 1`. -/
theorem exogenousTransition_sum_eq_one [Fintype S] [Fintype Z] [DecidableEq S]
    (f : S → A → Z → S) {pZ : Z → ℝ} (hpZ : ∑ z : Z, pZ z = 1) (s : S) (a : A) :
    ∑ s' : S, exogenousTransition f pZ s a s' = 1 := by
  simp only [exogenousTransition_def]
  rw [Finset.sum_comm]
  calc
    ∑ z : Z, ∑ s' : S, (if s' = f s a z then 1 else 0) * pZ z
      = ∑ z : Z, (∑ s' : S, (if s' = f s a z then (1 : ℝ) else 0)) * pZ z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ z : Z, pZ z := by
        simp [Finset.sum_ite_eq']
    _ = 1 := hpZ

/-- Exogenous collapse identity: integrating `V s'` against `exogenousTransition f pZ s a s'`
collapses to summing `V (f s a z) * pZ z` over exogenous realizations `z : Z`. -/
theorem sum_mul_exogenousTransition_eq [Fintype S] [Fintype Z] [DecidableEq S]
    (f : S → A → Z → S) (pZ : Z → ℝ) (V : S → ℝ) (s : S) (a : A) :
    ∑ s' : S, V s' * exogenousTransition f pZ s a s' = ∑ z : Z, V (f s a z) * pZ z := by
  simp only [exogenousTransition_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  calc
    ∑ s' : S, V s' * ((if s' = f s a z then 1 else 0) * pZ z)
      = ∑ s' : S, if s' = f s a z then V s' * pZ z else 0 := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        split_ifs <;> ring
    _ = V (f s a z) * pZ z := by
        simp [Finset.sum_ite_eq']

/-- Expected next-state value under an `exogenousTransition` collapses directly to an expectation
over `z : Z`. -/
theorem expectedNextValue_exogenousTransition [Fintype S] [Fintype Z] [DecidableEq S]
    {τ : ℕ} (M : FiniteHorizonMDP S A τ) (t : Fin τ) (f : S → A → Z → S) (pZ : Z → ℝ)
    (hT : M.transition t = exogenousTransition f pZ) (V : S → ℝ) (s : S) (a : A) :
    expectedNextValue M t V s a = ∑ z : Z, V (f s a z) * pZ z := by
  rw [expectedNextValue_def, hT]
  exact sum_mul_exogenousTransition_eq f pZ V s a

/-- Construct a `FiniteHorizonMDP` directly from deterministic exogenous transition dynamics
`f : Fin τ → S → A → Z → S` and stagewise exogenous distributions `pZ : Fin τ → Z → ℝ`. -/
def exogenousMDP [Fintype S] [Fintype Z] [DecidableEq S] {τ : ℕ}
    (feasibleActions : Fin τ → S → Finset A)
    (feasibleActions_nonempty : ∀ t s, (feasibleActions t s).Nonempty)
    (f : Fin τ → S → A → Z → S) (pZ : Fin τ → Z → ℝ)
    (hpZ_nonneg : ∀ t z, 0 ≤ pZ t z) (hpZ_sum : ∀ t, ∑ z : Z, pZ t z = 1)
    (immediateCost : Fin τ → S → A → ℝ) (terminalValue : S → ℝ)
    (discount : ℝ) (discount_nonneg : 0 ≤ discount) : FiniteHorizonMDP S A τ where
  feasibleActions := feasibleActions
  feasibleActions_nonempty := feasibleActions_nonempty
  transition t := exogenousTransition (f t) (pZ t)
  transition_nonneg t := exogenousTransition_nonneg (f t) (hpZ_nonneg t)
  transition_sum_eq_one t := exogenousTransition_sum_eq_one (f t) (hpZ_sum t)
  immediateCost := immediateCost
  terminalValue := terminalValue
  discount := discount
  discount_nonneg := discount_nonneg

end ExogenousTransition

/-! ### 6. Concrete nontrivial `Fin 2` witness -/

section ConcreteWitness

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Concrete 2-state (`Fin 2`), 2-action (`Fin 2`), 2-period (`τ = 2`) stochastic MDP with
discount `1 / 2`, state-dependent transition probabilities, and distinct action costs. -/
noncomputable def twoPeriodMDP : FiniteHorizonMDP (Fin 2) (Fin 2) 2 where
  feasibleActions _ _ := Finset.univ
  feasibleActions_nonempty _ _ := Finset.univ_nonempty
  transition
    | _, 0, 0, 0 => 1 / 2
    | _, 0, 0, 1 => 1 / 2
    | _, 0, 1, 0 => 1
    | _, 0, 1, 1 => 0
    | _, 1, 0, 0 => 1 / 4
    | _, 1, 0, 1 => 3 / 4
    | _, 1, 1, 0 => 3 / 4
    | _, 1, 1, 1 => 1 / 4
  transition_nonneg t s a s' := by
    rcases fin_two_cases t with rfl | rfl <;>
      rcases fin_two_cases s with rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      rcases fin_two_cases s' with rfl | rfl <;>
      norm_num
  transition_sum_eq_one t s a := by
    rw [Fin.sum_univ_two]
    rcases fin_two_cases t with rfl | rfl <;>
      rcases fin_two_cases s with rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      norm_num
  immediateCost
    | _, 0, 0 => 0
    | _, 0, 1 => 2
    | _, 1, 0 => 3
    | _, 1, 1 => 2
  terminalValue
    | 0 => 12
    | 1 => 0
  discount := 1 / 2
  discount_nonneg := by norm_num

/-- `twoPeriodMDP` is time-homogeneous across its two decision stages. -/
theorem twoPeriodMDP_isTimeHomogeneous : IsTimeHomogeneous twoPeriodMDP := by
  intro t₁ t₂
  refine ⟨rfl, ?_, ?_⟩
  · funext s a
    rcases fin_two_cases t₁ with rfl | rfl <;>
      rcases fin_two_cases t₂ with rfl | rfl <;>
      rcases fin_two_cases s with rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;> rfl
  · funext s a s'
    rcases fin_two_cases t₁ with rfl | rfl <;>
      rcases fin_two_cases t₂ with rfl | rfl <;>
      rcases fin_two_cases s with rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      rcases fin_two_cases s' with rfl | rfl <;> rfl

/-- Explicit optimal non-constant deterministic policy for `twoPeriodMDP`:
at `t = 0` choose `(0 ↦ 0, 1 ↦ 1)`; at `t = 1` choose `(0 ↦ 1, 1 ↦ 1)`. -/
noncomputable def twoPeriodOptimalPolicy : DeterministicPolicy twoPeriodMDP where
  act t s := match t, s with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, _ => 1
  act_mem _ _ := Finset.mem_univ _

/-- Constant action-`0` deterministic policy on `twoPeriodMDP` for strict suboptimality
comparison. -/
noncomputable def twoPeriodConstZeroPolicy : DeterministicPolicy twoPeriodMDP where
  act _ _ := 0
  act_mem _ _ := Finset.mem_univ _

private lemma twoPeriodMDP_bellmanStep_val (t : Fin 2) (v0 v1 : ℝ) (V : Fin 2 → ℝ)
    (hV0 : V 0 = v0) (hV1 : V 1 = v1) :
    bellmanStep twoPeriodMDP t V 0 = max (0 + (1 / 2) * (v0 * (1 / 2) + v1 * (1 / 2)))
        (-2 + (1 / 2) * (v0 * 1 + v1 * 0)) ∧
      bellmanStep twoPeriodMDP t V 1 = max (-3 + (1 / 2) * (v0 * (1 / 4) + v1 * (3 / 4)))
        (-2 + (1 / 2) * (v0 * (3 / 4) + v1 * (1 / 4))) := by
  have hsup : ∀ s : Fin 2, bellmanStep twoPeriodMDP t V s =
      max (-twoPeriodMDP.immediateCost t s 0 +
            twoPeriodMDP.discount * expectedNextValue twoPeriodMDP t V s 0)
          (-twoPeriodMDP.immediateCost t s 1 +
            twoPeriodMDP.discount * expectedNextValue twoPeriodMDP t V s 1) := by
    intro s
    refine le_antisymm ?_ ?_
    · rw [bellmanStep_le_iff]
      intro a _
      rcases fin_two_cases a with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact (le_bellmanStep_iff _ _ _ _ _).mpr ⟨0, Finset.mem_univ _, le_rfl⟩
      · exact (le_bellmanStep_iff _ _ _ _ _).mpr ⟨1, Finset.mem_univ _, le_rfl⟩
  rcases fin_two_cases t with rfl | rfl <;> constructor
  · rw [hsup 0]
    simp only [expectedNextValue_def, Fin.sum_univ_two, hV0, hV1]
    dsimp only [twoPeriodMDP]
    norm_num
  · rw [hsup 1]
    simp only [expectedNextValue_def, Fin.sum_univ_two, hV0, hV1]
    dsimp only [twoPeriodMDP]
  · rw [hsup 0]
    simp only [expectedNextValue_def, Fin.sum_univ_two, hV0, hV1]
    dsimp only [twoPeriodMDP]
    norm_num
  · rw [hsup 1]
    simp only [expectedNextValue_def, Fin.sum_univ_two, hV0, hV1]
    dsimp only [twoPeriodMDP]

/-- At stage `k = 1` (last period), the optimal value vector of `twoPeriodMDP` is `(4, 5 / 2)`. -/
theorem twoPeriodMDP_optimalValueRem_one :
    optimalValueRem twoPeriodMDP 1 (by decide) 0 = 4 ∧
      optimalValueRem twoPeriodMDP 1 (by decide) 1 = 5 / 2 := by
  have ht0 : twoPeriodMDP.terminalValue 0 = 12 := rfl
  have ht1 : twoPeriodMDP.terminalValue 1 = 0 := rfl
  have h := twoPeriodMDP_bellmanStep_val 1 12 0 twoPeriodMDP.terminalValue ht0 ht1
  simp_rw [optimalValueRem_succ]
  have hterm : optimalValueRem twoPeriodMDP 0 (by decide) = twoPeriodMDP.terminalValue := rfl
  have hidx : (⟨2 - (0 + 1), by decide⟩ : Fin 2) = 1 := rfl
  rw [hterm, hidx, h.1, h.2]
  constructor <;> norm_num

/-- Optimal value of `twoPeriodMDP` at initial state `0` is `13 / 8`. -/
theorem twoPeriodMDP_optimalValue_zero : optimalValue twoPeriodMDP 0 = 13 / 8 := by
  rw [optimalValue_def, optimalValueRem_succ]
  have hidx : (⟨2 - (1 + 1), by decide⟩ : Fin 2) = 0 := rfl
  rw [hidx]
  have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
    (optimalValueRem twoPeriodMDP 1 (by decide))
    twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
  rw [h.1]
  norm_num

/-- Optimal value of `twoPeriodMDP` at initial state `1` is `-3 / 16`. -/
theorem twoPeriodMDP_optimalValue_one : optimalValue twoPeriodMDP 1 = -3 / 16 := by
  rw [optimalValue_def, optimalValueRem_succ]
  have hidx : (⟨2 - (1 + 1), by decide⟩ : Fin 2) = 0 := rfl
  rw [hidx]
  have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
    (optimalValueRem twoPeriodMDP 1 (by decide))
    twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
  rw [h.2]
  norm_num

/-- Explicit verification that `twoPeriodOptimalPolicy` attains `optimalValue twoPeriodMDP` at
both states. -/
theorem policyValue_twoPeriodOptimalPolicy (s : Fin 2) :
    policyValue twoPeriodMDP twoPeriodOptimalPolicy.toStochastic s =
      optimalValue twoPeriodMDP s := by
  have h0 : policyValueRem twoPeriodMDP twoPeriodOptimalPolicy.toStochastic 0 (by decide) =
      twoPeriodMDP.terminalValue := rfl
  have h10 : policyValueRem twoPeriodMDP twoPeriodOptimalPolicy.toStochastic 1 (by decide) 0 =
      4 := by
    rw [policyValueRem_succ, policyStep_toStochastic]
    have hidx : (⟨2 - (0 + 1), by decide⟩ : Fin 2) = 1 := rfl
    rw [hidx, h0, expectedNextValue_def, Fin.sum_univ_two]
    dsimp only [twoPeriodMDP, twoPeriodOptimalPolicy]
    norm_num
  have h11 : policyValueRem twoPeriodMDP twoPeriodOptimalPolicy.toStochastic 1 (by decide) 1 =
      5 / 2 := by
    rw [policyValueRem_succ, policyStep_toStochastic]
    have hidx : (⟨2 - (0 + 1), by decide⟩ : Fin 2) = 1 := rfl
    rw [hidx, h0, expectedNextValue_def, Fin.sum_univ_two]
    dsimp only [twoPeriodMDP, twoPeriodOptimalPolicy]
    norm_num
  rcases fin_two_cases s with rfl | rfl
  · rw [twoPeriodMDP_optimalValue_zero, policyValue_def, policyValueRem_succ,
      policyStep_toStochastic]
    have hidx : (⟨2 - (1 + 1), by decide⟩ : Fin 2) = 0 := rfl
    rw [hidx, expectedNextValue_def, Fin.sum_univ_two, h10, h11]
    dsimp only [twoPeriodOptimalPolicy, twoPeriodMDP]
    norm_num
  · rw [twoPeriodMDP_optimalValue_one, policyValue_def, policyValueRem_succ,
      policyStep_toStochastic]
    have hidx : (⟨2 - (1 + 1), by decide⟩ : Fin 2) = 0 := rfl
    rw [hidx, expectedNextValue_def, Fin.sum_univ_two, h10, h11]
    dsimp only [twoPeriodOptimalPolicy, twoPeriodMDP]
    norm_num

/-- Strict suboptimality of `twoPeriodConstZeroPolicy` at state `0`: its value `3 / 4` is
strictly below `optimalValue twoPeriodMDP 0 = 13 / 8`. -/
theorem policyValue_twoPeriodConstZeroPolicy_lt :
    policyValue twoPeriodMDP twoPeriodConstZeroPolicy.toStochastic 0 <
      optimalValue twoPeriodMDP 0 := by
  have h0 : policyValueRem twoPeriodMDP twoPeriodConstZeroPolicy.toStochastic 0 (by decide) =
      twoPeriodMDP.terminalValue := rfl
  have h10 :
      policyValueRem twoPeriodMDP twoPeriodConstZeroPolicy.toStochastic 1 (by decide) 0 = 3 := by
    rw [policyValueRem_succ, policyStep_toStochastic]
    have hidx : (⟨2 - (0 + 1), by decide⟩ : Fin 2) = 1 := rfl
    rw [hidx, h0, expectedNextValue_def, Fin.sum_univ_two]
    dsimp only [twoPeriodMDP, twoPeriodConstZeroPolicy]
    norm_num
  have h11 : policyValueRem twoPeriodMDP twoPeriodConstZeroPolicy.toStochastic 1 (by decide) 1 =
      -3 / 2 := by
    rw [policyValueRem_succ, policyStep_toStochastic]
    have hidx : (⟨2 - (0 + 1), by decide⟩ : Fin 2) = 1 := rfl
    rw [hidx, h0, expectedNextValue_def, Fin.sum_univ_two]
    dsimp only [twoPeriodMDP, twoPeriodConstZeroPolicy]
    norm_num
  rw [twoPeriodMDP_optimalValue_zero, policyValue_def, policyValueRem_succ, policyStep_toStochastic]
  have hidx : (⟨2 - (1 + 1), by decide⟩ : Fin 2) = 0 := rfl
  rw [hidx, expectedNextValue_def, Fin.sum_univ_two, h10, h11]
  dsimp only [twoPeriodConstZeroPolicy, twoPeriodMDP]
  norm_num

/-- Uniqueness of the greedy maximizer at every `(t, s)` forces `optimalPolicy twoPeriodMDP`
to equal `twoPeriodOptimalPolicy`. -/
theorem optimalPolicy_twoPeriodMDP_eq : optimalPolicy twoPeriodMDP = twoPeriodOptimalPolicy := by
  ext t s
  have hspec := optimalPolicy_spec twoPeriodMDP t s
  have hV00 : bellmanStep twoPeriodMDP 0 (optimalValueRem twoPeriodMDP 1 (by decide)) 0 =
      13 / 8 := by
    have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
      (optimalValueRem twoPeriodMDP 1 (by decide))
      twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
    rw [h.1]; norm_num
  have hV01 : bellmanStep twoPeriodMDP 0 (optimalValueRem twoPeriodMDP 1 (by decide)) 1 =
      -3 / 16 := by
    have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
      (optimalValueRem twoPeriodMDP 1 (by decide))
      twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
    rw [h.2]; norm_num
  have hV10 : bellmanStep twoPeriodMDP 1 (optimalValueRem twoPeriodMDP 0 (by decide)) 0 = 4 := by
    have h := twoPeriodMDP_optimalValueRem_one.1
    rw [optimalValueRem_succ] at h
    exact h
  have hV11 : bellmanStep twoPeriodMDP 1 (optimalValueRem twoPeriodMDP 0 (by decide)) 1 =
      5 / 2 := by
    have h := twoPeriodMDP_optimalValueRem_one.2
    rw [optimalValueRem_succ] at h
    exact h
  rcases fin_two_cases t with rfl | rfl <;> rcases fin_two_cases s with rfl | rfl
  · have hV : optimalValueRem twoPeriodMDP (2 - ((0 : Fin 2).val + 1)) (Nat.sub_le _ _) =
        optimalValueRem twoPeriodMDP 1 (by decide) := rfl
    rw [hV, hV00, expectedNextValue_def, Fin.sum_univ_two, twoPeriodMDP_optimalValueRem_one.1,
      twoPeriodMDP_optimalValueRem_one.2] at hspec
    rcases fin_two_cases ((optimalPolicy twoPeriodMDP).act 0 0) with ha | ha
    · rw [ha]; rfl
    · exfalso; rw [ha] at hspec
      dsimp only [twoPeriodMDP] at hspec; norm_num at hspec
  · have hV : optimalValueRem twoPeriodMDP (2 - ((0 : Fin 2).val + 1)) (Nat.sub_le _ _) =
        optimalValueRem twoPeriodMDP 1 (by decide) := rfl
    rw [hV, hV01, expectedNextValue_def, Fin.sum_univ_two, twoPeriodMDP_optimalValueRem_one.1,
      twoPeriodMDP_optimalValueRem_one.2] at hspec
    rcases fin_two_cases ((optimalPolicy twoPeriodMDP).act 0 1) with ha | ha
    · exfalso; rw [ha] at hspec
      dsimp only [twoPeriodMDP] at hspec; norm_num at hspec
    · rw [ha]; rfl
  · have hV : optimalValueRem twoPeriodMDP (2 - ((1 : Fin 2).val + 1)) (Nat.sub_le _ _) =
        optimalValueRem twoPeriodMDP 0 (by decide) := rfl
    have ht0 : optimalValueRem twoPeriodMDP 0 (by decide) 0 = 12 := rfl
    have ht1 : optimalValueRem twoPeriodMDP 0 (by decide) 1 = 0 := rfl
    rw [hV, hV10, expectedNextValue_def, Fin.sum_univ_two, ht0, ht1] at hspec
    rcases fin_two_cases ((optimalPolicy twoPeriodMDP).act 1 0) with ha | ha
    · exfalso; rw [ha] at hspec
      dsimp only [twoPeriodMDP] at hspec; norm_num at hspec
    · rw [ha]; rfl
  · have hV : optimalValueRem twoPeriodMDP (2 - ((1 : Fin 2).val + 1)) (Nat.sub_le _ _) =
        optimalValueRem twoPeriodMDP 0 (by decide) := rfl
    have ht0 : optimalValueRem twoPeriodMDP 0 (by decide) 0 = 12 := rfl
    have ht1 : optimalValueRem twoPeriodMDP 0 (by decide) 1 = 0 := rfl
    rw [hV, hV11, expectedNextValue_def, Fin.sum_univ_two, ht0, ht1] at hspec
    rcases fin_two_cases ((optimalPolicy twoPeriodMDP).act 1 1) with ha | ha
    · exfalso; rw [ha] at hspec
      dsimp only [twoPeriodMDP] at hspec; norm_num at hspec
    · rw [ha]; rfl

/-- Concrete witness for the `\label{eq:backdp2}` index shift: iterating
`bellmanStep twoPeriodMDP 0` twice starting from `V_2 = optimalValueRem twoPeriodMDP 1 _` gives
`23 / 64 ≠ 13 / 8 = V_1(0)`, whereas starting from `V_3 = twoPeriodMDP.terminalValue` recovers
`V_1` by `optimalValue_eq_iterate_bellmanStep`. -/
theorem twoPeriodMDP_backdp2_shift_ne :
    ((bellmanStep twoPeriodMDP 0)^[2] (optimalValueRem twoPeriodMDP 1 (by decide))) 0 ≠
      optimalValue twoPeriodMDP 0 := by
  have h1 :
      bellmanStep twoPeriodMDP 0 (optimalValueRem twoPeriodMDP 1 (by decide)) 0 = 13 / 8 := by
    have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
      (optimalValueRem twoPeriodMDP 1 (by decide))
      twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
    rw [h.1]
    norm_num
  have h2 : bellmanStep twoPeriodMDP 0 (optimalValueRem twoPeriodMDP 1 (by decide)) 1 =
      -3 / 16 := by
    have h := twoPeriodMDP_bellmanStep_val 0 4 (5 / 2)
      (optimalValueRem twoPeriodMDP 1 (by decide))
      twoPeriodMDP_optimalValueRem_one.1 twoPeriodMDP_optimalValueRem_one.2
    rw [h.2]
    norm_num
  have hstep2 := twoPeriodMDP_bellmanStep_val 0 (13 / 8) (-3 / 16)
    (bellmanStep twoPeriodMDP 0 (optimalValueRem twoPeriodMDP 1 (by decide))) h1 h2
  rw [Function.iterate_succ_apply', Function.iterate_one, hstep2.1, twoPeriodMDP_optimalValue_zero]
  norm_num

end ConcreteWitness

end Papers.arxiv_2505_01808.DrayageProcurement

end
