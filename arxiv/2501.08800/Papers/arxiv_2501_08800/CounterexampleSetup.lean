module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08800.Contraction
public import Papers.arxiv_2501_08800.EpisodeFiltration

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample Setup: Single-State MDP, Dense Set $\mathbb{H}$, and Zone Transitions

This module formalizes the foundational objects and single-step transition analysis for
Subsection 2.3 Proposition 4 and Section 8 (`\label{counterex}`, Figure 1
`Dessin.pdf`, Steps 1–2, and Remark 13 `\label{rkHH}`) of Sylvain Delattre and Nicolas Fournier,
*Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm*
(`arXiv:2501.08800`):

1. **Single-state two-action MDP**: `counterexMDP` on state space `Unit` and action space `Bool`,
   extremal stationary Markov policies `counterexPi0` ($\pi_0$) and `counterexPi1` ($\pi_1$), and
   exact evaluations of `valueSM`, `qValueSM`, `optValue`, and `optQValue`.
2. **Countable dense set $\mathbb{H}$ (Remark 13 `\label{rkHH}`)**: `counterexDenseSet`, its
   countability, density of both $\mathbb{H}$ and $\mathbb{R} \setminus \mathbb{H}$, and rational
   affine invariance for arbitrary $\gamma \in (1/2, 1)$ (rational or irrational).
3. **Zones $Z_1, Z_2, Z_3, Z_4$, deterministic orbit, and single-step transitions (Section 8,
   Steps 1–2)**: ordering of zone thresholds, choice of initial pair $(u_0, v_0) \in Z_1$ and step
   parameter $q \in \mathbb{Q}$, deterministic paths and first-visit returns, state recursion
   `CounterexState` / `detCounterexState`, and the four single-step zone transitions
   `det_step_zone1`–`det_step_zone4`.

## Main declarations

* `Papers.arxiv_2501_08800.counterexMDP`, `Papers.arxiv_2501_08800.counterexPi0`,
  `Papers.arxiv_2501_08800.counterexPi1`,
  `Papers.arxiv_2501_08800.valueSM_counterexPi0`,
  `Papers.arxiv_2501_08800.valueSM_counterexPi1`,
  `Papers.arxiv_2501_08800.qValueSM_counterexPi0_false`,
  `Papers.arxiv_2501_08800.qValueSM_counterexPi0_true`,
  `Papers.arxiv_2501_08800.qValueSM_counterexPi0_true_ne_inv_one_sub`,
  `Papers.arxiv_2501_08800.qValueSM_counterexPi1_false`,
  `Papers.arxiv_2501_08800.qValueSM_counterexPi1_true`,
  `Papers.arxiv_2501_08800.optValue_counterexMDP`,
  `Papers.arxiv_2501_08800.optQValue_counterexMDP_false`,
  `Papers.arxiv_2501_08800.optQValue_counterexMDP_true`.
* `Papers.arxiv_2501_08800.counterexDenseSet`,
  `Papers.arxiv_2501_08800.countable_counterexDenseSet`,
  `Papers.arxiv_2501_08800.dense_counterexDenseSet`,
  `Papers.arxiv_2501_08800.dense_compl_counterexDenseSet`,
  `Papers.arxiv_2501_08800.counterexDenseSet_affine_mem`,
  `Papers.arxiv_2501_08800.counterexDenseSet_affine_notMem`.
* `Papers.arxiv_2501_08800.zone1`, `Papers.arxiv_2501_08800.zone2`,
  `Papers.arxiv_2501_08800.zone3`, `Papers.arxiv_2501_08800.zone4`,
  `Papers.arxiv_2501_08800.CounterexState`,
  `Papers.arxiv_2501_08800.detCounterexState`,
  `Papers.arxiv_2501_08800.det_step_zone1`,
  `Papers.arxiv_2501_08800.det_step_zone2`,
  `Papers.arxiv_2501_08800.det_step_zone3`,
  `Papers.arxiv_2501_08800.det_step_zone4`.

## Source correspondence

* Subsection 2.3, Proposition 4 in
  `3revision.tex` (lines 466–474).
* Section 8 (`\label{counterex}`, Figure 1 `Dessin.pdf`, Steps 1–2, Remark 13 `\label{rkHH}`) in
  `3revision.tex` (lines 1327–1526, 1560–1578).

## Formalization Notes

* In `3revision.tex` (line 1351), the unreferenced illustrative
  display prints $Q_{\pi_0}(e, 1) = 1/(1-\gamma)$ for $Q_{\pi_1}(e, 1) = 1/(1-\gamma)$ (a
  typographical subscript slip); see `README.md#formalization-notes` (§2) and
  `qValueSM_counterexPi0_true_ne_inv_one_sub`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Counterexample MDP and extremal policies -/

section CounterexMDP

/-- Single-state, two-action deterministic MDP: action `false` yields deterministic reward `0` and
action `true` yields deterministic reward `1`, with discount factor `γ ∈ [0, 1)`. -/
def counterexMDP (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : FiniteMDP Unit (fun _ ↦ Bool) where
  P := fun _ ↦ PMF.pure ()
  S := fun z _ ↦ Measure.dirac (if z.2 then (1 : ℝ) else 0)
  isProb_S := fun _ _ ↦ Measure.dirac.isProbabilityMeasure
  sq_integrable_S := fun _ _ ↦ integrable_dirac (by simp)
  γ := γ
  γ_nonneg := hγ0
  γ_lt_one := hγ1

/-- Definitional evaluation of `(counterexMDP γ hγ0 hγ1).γ`. -/
@[simp] lemma counterexMDP_γ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).γ = γ := by rfl

/-- Definitional evaluation of `(counterexMDP γ hγ0 hγ1).P`. -/
@[simp] lemma counterexMDP_P (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (z : StateAction Unit (fun _ ↦ Bool)) :
    (counterexMDP γ hγ0 hγ1).P z = PMF.pure () := by rfl

/-- Definitional evaluation of `(counterexMDP γ hγ0 hγ1).S`. -/
@[simp] lemma counterexMDP_S (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (z : StateAction Unit (fun _ ↦ Bool)) (y : Unit) :
    (counterexMDP γ hγ0 hγ1).S z y = Measure.dirac (if z.2 then (1 : ℝ) else 0) := by rfl

/-- Deterministic stationary Markov policy choosing action `a : Bool` in the unique state `()`. -/
def counterexPi (a : Bool) : SMPolicy Unit (fun _ ↦ Bool) :=
  fun _ ↦ PMF.pure a

/-- Definitional evaluation of `counterexPi`. -/
@[simp] lemma counterexPi_apply (a : Bool) (x : Unit) :
    counterexPi a x = PMF.pure a := by rfl

/-- Extremal policy $\pi_0$ always choosing action `false`. -/
abbrev counterexPi0 : SMPolicy Unit (fun _ ↦ Bool) := counterexPi false

/-- Extremal policy $\pi_1$ always choosing action `true`. -/
abbrev counterexPi1 : SMPolicy Unit (fun _ ↦ Bool) := counterexPi true

/-- Instantaneous reward in `counterexMDP`: `0` for `false` and `1` for `true`. -/
@[simp] lemma instantReward_counterexMDP (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a : Bool) :
    (counterexMDP γ hγ0 hγ1).instantReward ⟨(), a⟩ = if a then (1 : ℝ) else 0 := by
  rw [FiniteMDP.instantReward_def]
  simp only [Fintype.sum_unique, counterexMDP_P, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    FiniteMDP.meanReward_def, counterexMDP_S, integral_dirac]

/-- Value of `counterexPi0` in `counterexMDP` is `0`. -/
@[simp] theorem valueSM_counterexPi0 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).valueSM counterexPi0 () = 0 := by
  have hfix : (counterexMDP γ hγ0 hγ1).policyBellmanOp counterexPi0 (fun _ ↦ (0 : ℝ)) =
      fun _ ↦ (0 : ℝ) := by
    funext x
    cases x
    rw [FiniteMDP.policyBellmanOp_def, FiniteMDP.policyReward_def, FiniteMDP.policyTransEval_def]
    simp [FiniteMDP.policyTrans_def]
  have heq := (counterexMDP γ hγ0 hγ1).eq_valueSM_of_policyBellmanOp_fixedPoint counterexPi0 hfix
  exact (congrFun heq ()).symm

/-- Value of `counterexPi1` in `counterexMDP` is `1 / (1 - γ)`. -/
@[simp] theorem valueSM_counterexPi1 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).valueSM counterexPi1 () = 1 / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  have hfix : (counterexMDP γ hγ0 hγ1).policyBellmanOp counterexPi1 (fun _ ↦ 1 / (1 - γ)) =
      fun _ ↦ 1 / (1 - γ) := by
    funext x
    cases x
    rw [FiniteMDP.policyBellmanOp_def, FiniteMDP.policyReward_def, FiniteMDP.policyTransEval_def]
    have hpf : (PMF.pure true) false = 0 := PMF.pure_apply_of_ne true false (by decide)
    simp only [Fintype.sum_bool, Fintype.sum_unique, counterexPi_apply, PMF.pure_apply_self, hpf,
      ENNReal.toReal_one, ENNReal.toReal_zero, instantReward_counterexMDP, ite_true,
      one_mul, FiniteMDP.policyTrans_def, counterexMDP_P, counterexMDP_γ, add_zero]
    field_simp [hne]
    ring
  have heq := (counterexMDP γ hγ0 hγ1).eq_valueSM_of_policyBellmanOp_fixedPoint counterexPi1 hfix
  exact (congrFun heq ()).symm

/-- Q-value of `counterexPi0` at `((), false)` is `0`. -/
@[simp] theorem qValueSM_counterexPi0_false (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).qValueSM counterexPi0 ⟨(), false⟩ = 0 := by
  rw [((counterexMDP γ hγ0 hγ1).qValueSM_bellman_identities counterexPi0 ⟨(), false⟩).2]
  simp [PUnit.default_eq_unit]

/-- Q-value of `counterexPi0` at `((), true)` is `1`. -/
@[simp] theorem qValueSM_counterexPi0_true (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).qValueSM counterexPi0 ⟨(), true⟩ = 1 := by
  rw [((counterexMDP γ hγ0 hγ1).qValueSM_bellman_identities counterexPi0 ⟨(), true⟩).2]
  simp [PUnit.default_eq_unit]

/-- Direct disproof of the typographical display $Q_{\pi_0}(e, 1) = 1 / (1 - \gamma)$ at
`3revision.tex`, line 1351: for every `γ ∈ (0, 1)`, `Q_{\pi_0}((), true) = 1 ≠ 1 / (1 - γ)`. -/
theorem qValueSM_counterexPi0_true_ne_inv_one_sub {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0.le hγ1).qValueSM counterexPi0 ⟨(), true⟩ ≠ 1 / (1 - γ) := by
  rw [qValueSM_counterexPi0_true]
  intro h
  have h1m : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  have hmul : (1 : ℝ) * (1 - γ) = 1 :=
    (congrArg (· * (1 - γ)) h).trans (div_mul_cancel₀ 1 h1m)
  linarith

/-- Q-value of `counterexPi1` at `((), false)` is `γ / (1 - γ)`. -/
@[simp] theorem qValueSM_counterexPi1_false (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).qValueSM counterexPi1 ⟨(), false⟩ = γ / (1 - γ) := by
  rw [((counterexMDP γ hγ0 hγ1).qValueSM_bellman_identities counterexPi1 ⟨(), false⟩).2]
  simp only [instantReward_counterexMDP, Bool.false_eq_true, ↓reduceIte, zero_add,
    counterexMDP_γ, Fintype.sum_unique, counterexMDP_P, PUnit.default_eq_unit,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul, valueSM_counterexPi1]
  ring

/-- Q-value of `counterexPi1` at `((), true)` is `1 / (1 - γ)`. -/
@[simp] theorem qValueSM_counterexPi1_true (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).qValueSM counterexPi1 ⟨(), true⟩ = 1 / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  rw [((counterexMDP γ hγ0 hγ1).qValueSM_bellman_identities counterexPi1 ⟨(), true⟩).2]
  simp only [instantReward_counterexMDP, ↓reduceIte, counterexMDP_γ, Fintype.sum_unique,
    counterexMDP_P, PUnit.default_eq_unit, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    valueSM_counterexPi1]
  field_simp [hne]
  ring

/-- Optimal value function of `counterexMDP` is `1 / (1 - γ)`. -/
@[simp] theorem optValue_counterexMDP (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).optValue () = 1 / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  have hfix : (counterexMDP γ hγ0 hγ1).bellmanOp (fun _ ↦ 1 / (1 - γ)) =
      fun _ ↦ 1 / (1 - γ) := by
    funext x
    cases x
    rw [FiniteMDP.bellmanOp_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun a _ ↦ ?_
      simp only [instantReward_counterexMDP, FiniteMDP.transEval_def, Fintype.sum_unique,
        counterexMDP_P, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, counterexMDP_γ]
      have hpos : 0 < 1 - γ := sub_pos.2 hγ1
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [mul_one_div, div_le_div_iff_of_pos_right hpos]
        exact hγ1.le
      · simp only [↓reduceIte]
        have hEq : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
        exact hEq.le
    · refine le_trans ?_ (Finset.le_sup' (f := fun a : Bool ↦
        (counterexMDP γ hγ0 hγ1).instantReward ⟨(), a⟩ +
          (counterexMDP γ hγ0 hγ1).γ *
            (counterexMDP γ hγ0 hγ1).transEval (fun _ ↦ 1 / (1 - γ)) ⟨(), a⟩)
        (Finset.mem_univ true))
      simp only [instantReward_counterexMDP, ↓reduceIte, FiniteMDP.transEval_def,
        Fintype.sum_unique, counterexMDP_P, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        counterexMDP_γ]
      have hEq : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
      exact hEq.ge
  have hopt := (counterexMDP γ hγ0 hγ1).optValue_eq_bellmanOp_fixedPoint
  exact (congrFun (hopt.2 _ hfix) ()).symm

/-- Optimal Q-value at `((), false)` in `counterexMDP` is `γ / (1 - γ)`. -/
@[simp] theorem optQValue_counterexMDP_false (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).optQValue ⟨(), false⟩ = γ / (1 - γ) := by
  rw [((counterexMDP γ hγ0 hγ1).optQValue_bellman ⟨(), false⟩).2]
  simp only [instantReward_counterexMDP, Bool.false_eq_true, ↓reduceIte, zero_add,
    counterexMDP_γ, Fintype.sum_unique, counterexMDP_P, PUnit.default_eq_unit,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul, optValue_counterexMDP]
  ring

/-- Optimal Q-value at `((), true)` in `counterexMDP` is `1 / (1 - γ)`. -/
@[simp] theorem optQValue_counterexMDP_true (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).optQValue ⟨(), true⟩ = 1 / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  rw [((counterexMDP γ hγ0 hγ1).optQValue_bellman ⟨(), true⟩).2]
  simp only [instantReward_counterexMDP, ↓reduceIte, counterexMDP_γ, Fintype.sum_unique,
    counterexMDP_P, PUnit.default_eq_unit, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    optValue_counterexMDP]
  field_simp [hne]
  ring

/-- When `ε ≡ 0` and `Q ⟨(), false⟩ < Q ⟨(), true⟩`, `epsGreedyPolicy ε Q = counterexPi1`. -/
lemma epsGreedyPolicy_zero_of_lt {Q : StateAction Unit (fun _ ↦ Bool) → ℝ}
    (hlt : Q ⟨(), false⟩ < Q ⟨(), true⟩) :
    epsGreedyPolicy (fun _ ↦ (0 : ℝ)) Q = counterexPi1 := by
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  have harg : argmaxSet (fun b : Bool ↦ Q ⟨(), b⟩) = {true} := by
    ext b
    rw [mem_argmaxSet_iff_eq_sup', Finset.mem_singleton]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun a : Bool ↦ Q ⟨(), a⟩) =
        Q ⟨(), true⟩ := by
      simp [huniv, sup_eq_left.2 hlt.le]
    rw [hsup]
    cases b with
    | false => simp [hlt.ne]
    | true => simp
  funext x
  cases x
  ext a
  rw [epsGreedyPolicy_apply, harg]
  cases a with
  | false => simp
  | true => simp

/-- When `ε ≡ 0` and `Q ⟨(), true⟩ < Q ⟨(), false⟩`, `epsGreedyPolicy ε Q = counterexPi0`. -/
lemma epsGreedyPolicy_zero_of_gt {Q : StateAction Unit (fun _ ↦ Bool) → ℝ}
    (hgt : Q ⟨(), true⟩ < Q ⟨(), false⟩) :
    epsGreedyPolicy (fun _ ↦ (0 : ℝ)) Q = counterexPi0 := by
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  have harg : argmaxSet (fun b : Bool ↦ Q ⟨(), b⟩) = {false} := by
    ext b
    rw [mem_argmaxSet_iff_eq_sup', Finset.mem_singleton]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun a : Bool ↦ Q ⟨(), a⟩) =
        Q ⟨(), false⟩ := by
      simp [huniv, sup_eq_right.2 hgt.le]
    rw [hsup]
    cases b with
    | false => simp
    | true => simp [hgt.ne]
  funext x
  cases x
  ext a
  rw [epsGreedyPolicy_apply, harg]
  cases a with
  | false => simp
  | true => simp

end CounterexMDP

/-! ### Remark 13: countable dense invariant set $\mathbb{H}$ -/

section DenseSet

/-- Countable dense set $\mathbb{H}(\gamma) = \{q + q'/(1-\gamma) + q''\gamma/(1-\gamma) :
q, q', q'' \in \mathbb{Q}\}$, used to keep the orbit off the diagonal and horizontal boundary for
arbitrary (rational or irrational) $\gamma \in (1/2, 1)$. -/
def counterexDenseSet (γ : ℝ) : Set ℝ :=
  {x | ∃ q q' q'' : ℚ, x = (q : ℝ) + (q' : ℝ) / (1 - γ) + (q'' : ℝ) * (γ / (1 - γ))}

/-- Membership characterization of `counterexDenseSet`. -/
@[simp] lemma mem_counterexDenseSet_iff (γ x : ℝ) :
    x ∈ counterexDenseSet γ ↔
      ∃ q q' q'' : ℚ, x = (q : ℝ) + (q' : ℝ) / (1 - γ) + (q'' : ℝ) * (γ / (1 - γ)) := by rfl

/-- Every rational number lies in `counterexDenseSet γ`. -/
lemma ratCast_mem_counterexDenseSet (γ : ℝ) (q : ℚ) :
    (q : ℝ) ∈ counterexDenseSet γ := by
  rw [mem_counterexDenseSet_iff]
  exact ⟨q, 0, 0, by simp⟩

/-- The horizontal zone boundary `1 / (2 * (1 - γ))` lies in `counterexDenseSet γ`. -/
lemma half_div_one_sub_mem_counterexDenseSet (γ : ℝ) :
    1 / (2 * (1 - γ)) ∈ counterexDenseSet γ := by
  rw [mem_counterexDenseSet_iff]
  refine ⟨0, 1 / 2, 0, ?_⟩
  push_cast
  rw [zero_add, zero_mul, add_zero, div_div]

/-- `counterexDenseSet γ` is countable. -/
theorem countable_counterexDenseSet (γ : ℝ) :
    (counterexDenseSet γ).Countable := by
  let f : ℚ × ℚ × ℚ → ℝ := fun p ↦
    (p.1 : ℝ) + (p.2.1 : ℝ) / (1 - γ) + (p.2.2 : ℝ) * (γ / (1 - γ))
  have hsub : counterexDenseSet γ ⊆ Set.range f := by
    rintro x hx
    rw [mem_counterexDenseSet_iff] at hx
    rcases hx with ⟨q, q', q'', rfl⟩
    exact ⟨(q, q', q''), rfl⟩
  exact (Set.countable_range f).mono hsub

/-- `counterexDenseSet γ` is dense in `ℝ`. -/
theorem dense_counterexDenseSet (γ : ℝ) :
    Dense (counterexDenseSet γ) := by
  refine Rat.denseRange_cast.mono ?_
  rintro _ ⟨q, rfl⟩
  exact ratCast_mem_counterexDenseSet γ q

/-- The complement `(counterexDenseSet γ)ᶜ` is dense in `ℝ`. -/
theorem dense_compl_counterexDenseSet (γ : ℝ) :
    Dense (counterexDenseSet γ)ᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ U := by
    intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnot : ¬ (Set.Ioo (x - ε) (x + ε)).Countable := by
    intro hc
    have hzero : volume (Set.Ioo (x - ε) (x + ε)) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at hzero
    have hpos : (0 : ℝ) < (x + ε) - (x - ε) := by linarith
    exact (ENNReal.ofReal_pos.2 hpos).ne' hzero
  have hne : (Set.Ioo (x - ε) (x + ε) ∩ (counterexDenseSet γ)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : Set.Ioo (x - ε) (x + ε) ⊆ counterexDenseSet γ := by
      intro y hy
      by_contra hnotmem
      have : y ∈ Set.Ioo (x - ε) (x + ε) ∩ (counterexDenseSet γ)ᶜ := ⟨hy, hnotmem⟩
      rw [hemp] at this
      exact this
    exact hnot ((countable_counterexDenseSet γ).mono hle)
  obtain ⟨y, hy1, hy2⟩ := hne
  exact ⟨y, hsub hy1, hy2⟩

/-- Rational affine invariance of `counterexDenseSet γ`. -/
theorem counterexDenseSet_affine_mem {γ u : ℝ} (hu : u ∈ counterexDenseSet γ) (p p' : ℚ) :
    (p : ℝ) * u + (p' : ℝ) * (γ / (1 - γ)) ∈ counterexDenseSet γ := by
  rw [mem_counterexDenseSet_iff] at hu ⊢
  rcases hu with ⟨q, q', q'', rfl⟩
  refine ⟨p * q, p * q', p * q'' + p', ?_⟩
  push_cast
  ring

/-- Rational affine invariance of `(counterexDenseSet γ)ᶜ`. -/
theorem counterexDenseSet_affine_notMem {γ v : ℝ} (hv : v ∉ counterexDenseSet γ)
    {p : ℚ} (hp : p ≠ 0) (p' p'' : ℚ) :
    (p : ℝ) * v + (p' : ℝ) + (p'' : ℝ) / (1 - γ) ∉ counterexDenseSet γ := by
  intro hmem
  rw [mem_counterexDenseSet_iff] at hmem
  rcases hmem with ⟨q, q', q'', hq⟩
  apply hv
  rw [mem_counterexDenseSet_iff]
  refine ⟨p⁻¹ * (q - p'), p⁻¹ * (q' - p''), p⁻¹ * q'', ?_⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h1 : (p : ℝ) * v =
      ((q : ℝ) - (p' : ℝ)) + ((q' : ℝ) - (p'' : ℝ)) / (1 - γ) +
        (q'' : ℝ) * (γ / (1 - γ)) := by
    rw [sub_div]
    linarith
  have h2 : v = (p : ℝ)⁻¹ * ((p : ℝ) * v) := by field_simp [hpR]
  rw [h2, h1]
  push_cast
  ring

end DenseSet

/-! ### Zones $Z_1, Z_2, Z_3, Z_4$ and deterministic orbit setup -/

section ZonesAndOrbit

/-- Upper-left cyclic zone $Z_1$ in the $(u, v)$-plane. -/
def zone1 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ p.1 < p.2 ∧ 1 / (2 * (1 - γ)) < p.2 ∧ p.2 < (1 + 2 * γ) / (4 * (1 - γ))}

/-- Upper-right cyclic zone $Z_2$ in the $(u, v)$-plane. -/
def zone2 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < p.1 ∧ p.1 < γ / (1 - γ) ∧ 1 / (2 * (1 - γ)) < p.2 ∧
    p.2 < (1 + 2 * γ) / (4 * (1 - γ))}

/-- Lower-right cyclic zone $Z_3$ in the $(u, v)$-plane. -/
def zone3 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < p.1 ∧ p.1 < γ / (1 - γ) ∧ (3 - 2 * γ) / (4 * (1 - γ)) < p.2 ∧
    p.2 < 1 / (2 * (1 - γ))}

/-- Lower-left cyclic zone $Z_4$ in the $(u, v)$-plane. -/
def zone4 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ p.1 < p.2 ∧ (3 - 2 * γ) / (4 * (1 - γ)) < p.2 ∧ p.2 < 1 / (2 * (1 - γ))}

/-- Membership characterization of `zone1`. -/
@[simp] lemma mem_zone1_iff (γ : ℝ) (p : ℝ × ℝ) :
    p ∈ zone1 γ ↔
      1 < p.1 ∧ p.1 < p.2 ∧ 1 / (2 * (1 - γ)) < p.2 ∧ p.2 < (1 + 2 * γ) / (4 * (1 - γ)) := by
  rfl

/-- Membership characterization of `zone2`. -/
@[simp] lemma mem_zone2_iff (γ : ℝ) (p : ℝ × ℝ) :
    p ∈ zone2 γ ↔
      p.2 < p.1 ∧ p.1 < γ / (1 - γ) ∧ 1 / (2 * (1 - γ)) < p.2 ∧
        p.2 < (1 + 2 * γ) / (4 * (1 - γ)) := by
  rfl

/-- Membership characterization of `zone3`. -/
@[simp] lemma mem_zone3_iff (γ : ℝ) (p : ℝ × ℝ) :
    p ∈ zone3 γ ↔
      p.2 < p.1 ∧ p.1 < γ / (1 - γ) ∧ (3 - 2 * γ) / (4 * (1 - γ)) < p.2 ∧
        p.2 < 1 / (2 * (1 - γ)) := by
  rfl

/-- Membership characterization of `zone4`. -/
@[simp] lemma mem_zone4_iff (γ : ℝ) (p : ℝ × ℝ) :
    p ∈ zone4 γ ↔
      1 < p.1 ∧ p.1 < p.2 ∧ (3 - 2 * γ) / (4 * (1 - γ)) < p.2 ∧ p.2 < 1 / (2 * (1 - γ)) := by
  rfl

/-- Strict ordering of the six zone threshold values when `γ ∈ (1/2, 1)`. -/
theorem zone_thresholds_lt {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1) :
    1 < (3 - 2 * γ) / (4 * (1 - γ)) ∧
    (3 - 2 * γ) / (4 * (1 - γ)) < 1 / (2 * (1 - γ)) ∧
    1 / (2 * (1 - γ)) < (1 + 2 * γ) / (4 * (1 - γ)) ∧
    (1 + 2 * γ) / (4 * (1 - γ)) < γ / (1 - γ) ∧
    γ / (1 - γ) < 1 / (1 - γ) := by
  have h1m : 0 < 1 - γ := by linarith
  have h4 : 0 < 4 * (1 - γ) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h4]; linarith
  · rw [div_lt_div_iff₀ h4 (by linarith : 0 < 2 * (1 - γ))]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith : 0 < 2 * (1 - γ)) h4]; nlinarith
  · rw [div_lt_div_iff₀ h4 h1m]; nlinarith
  · exact div_lt_div_of_pos_right hγ_hi h1m

/-- Existence of an initial pair `(u₀, v₀) ∈ zone1 γ` with `u₀ ∈ counterexDenseSet γ` and
`v₀ ∉ counterexDenseSet γ`. -/
theorem exists_init_mem_zone1 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1) :
    ∃ u₀ v₀ : ℝ, (u₀, v₀) ∈ zone1 γ ∧ u₀ ∈ counterexDenseSet γ ∧ v₀ ∉ counterexDenseSet γ := by
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have hv_int : (Set.Ioo (1 / (2 * (1 - γ))) ((1 + 2 * γ) / (4 * (1 - γ))) ∩
      (counterexDenseSet γ)ᶜ).Nonempty :=
    (dense_compl_counterexDenseSet γ).inter_open_nonempty _ isOpen_Ioo
      (Set.nonempty_Ioo.2 ht.2.2.1)
  obtain ⟨v₀, ⟨hv_lo, hv_hi⟩, hv_not⟩ := hv_int
  have h1v : 1 < v₀ := lt_trans (lt_trans ht.1 ht.2.1) hv_lo
  have hu_int : (Set.Ioo (1 : ℝ) v₀ ∩ counterexDenseSet γ).Nonempty :=
    (dense_counterexDenseSet γ).inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 h1v)
  obtain ⟨u₀, ⟨hu_lo, hu_hi⟩, hu_mem⟩ := hu_int
  exact ⟨u₀, v₀, ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩, hu_mem, hv_not⟩

/-- Existence of a rational step-size constant `q ∈ (0, γ/2 - 1/4)` satisfying all four bounds
needed to keep single-step updates inside adjacent zones. -/
theorem exists_rat_step_const {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1) :
    ∃ q : ℚ,
      0 < (q : ℝ) ∧
      (q : ℝ) < 1 / 4 ∧
      (q : ℝ) < γ - 1 / 2 ∧
      (q : ℝ) < γ / 2 - 1 / 4 ∧
      (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ) := by
  have hpos : (0 : ℝ) < γ / 2 - 1 / 4 := by linarith
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hpos
  have h32_pos : 0 < 3 - 2 * γ := by linarith
  have hq4 : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ) := by
    refine lt_trans hq1 ?_
    rw [show γ / 2 - 1 / 4 = (2 * γ - 1) / 4 by ring]
    exact div_lt_div_of_pos_left (by linarith) h32_pos (by linarith)
  exact ⟨q, hq0, by linarith, by linarith, hq1, hq4⟩

/-- Action selector `counterexAction γ Q`: returns `false` when `(Q((), false), Q((), true))`
lies in `zone1 γ ∪ zone3 γ` and `true` otherwise. -/
def counterexAction (γ : ℝ) (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) : Bool :=
  by
    classical
    exact if (Q ⟨(), false⟩, Q ⟨(), true⟩) ∈ zone1 γ ∪ zone3 γ then false else true

/-- Measurability of `zone1 γ`. -/
lemma measurableSet_zone1 (γ : ℝ) : MeasurableSet (zone1 γ) := by
  have hopen : IsOpen (({p : ℝ × ℝ | (1 : ℝ) < p.1} ∩ {p | p.1 < p.2}) ∩
      ({p | 1 / (2 * (1 - γ)) < p.2} ∩ {p | p.2 < (1 + 2 * γ) / (4 * (1 - γ))})) :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_snd)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  convert hopen.measurableSet using 1
  ext p
  simp [zone1, and_assoc]

/-- Measurability of `zone3 γ`. -/
lemma measurableSet_zone3 (γ : ℝ) : MeasurableSet (zone3 γ) := by
  have hopen : IsOpen (({p : ℝ × ℝ | p.2 < p.1} ∩ {p | p.1 < γ / (1 - γ)}) ∩
      ({p | (3 - 2 * γ) / (4 * (1 - γ)) < p.2} ∩ {p | p.2 < 1 / (2 * (1 - γ))})) :=
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  convert hopen.measurableSet using 1
  ext p
  simp [zone3, and_assoc]

/-- Characterization of when `counterexAction γ Q = false`. -/
lemma counterexAction_eq_false_iff (γ : ℝ) (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) :
    counterexAction γ Q = false ↔ (Q ⟨(), false⟩, Q ⟨(), true⟩) ∈ zone1 γ ∪ zone3 γ := by
  classical
  dsimp only [counterexAction]
  split_ifs with h <;> simp [h]

/-- Characterization of when `counterexAction γ Q = true`. -/
lemma counterexAction_eq_true_iff (γ : ℝ) (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) :
    counterexAction γ Q = true ↔ (Q ⟨(), false⟩, Q ⟨(), true⟩) ∉ zone1 γ ∪ zone3 γ := by
  classical
  dsimp only [counterexAction]
  split_ifs with h <;> simp [h]

/-- On `zone1 γ ∪ zone3 γ`, `counterexAction γ Q = false`. -/
lemma counterexAction_eq_false {γ : ℝ} {Q : StateAction Unit (fun _ ↦ Bool) → ℝ}
    (h : (Q ⟨(), false⟩, Q ⟨(), true⟩) ∈ zone1 γ ∪ zone3 γ) :
    counterexAction γ Q = false :=
  (counterexAction_eq_false_iff γ Q).2 h

/-- On `zone2 γ ∪ zone4 γ`, `counterexAction γ Q = true`. -/
lemma counterexAction_eq_true {γ : ℝ} {Q : StateAction Unit (fun _ ↦ Bool) → ℝ}
    (h : (Q ⟨(), false⟩, Q ⟨(), true⟩) ∈ zone2 γ ∪ zone4 γ) :
    counterexAction γ Q = true := by
  rw [counterexAction_eq_true_iff]
  rintro (h1 | h3) <;> rcases h with h2 | h4
  · linarith [h1.2.1, h2.1]
  · linarith [h1.2.2.1, h4.2.2.2]
  · linarith [h3.2.2.2, h2.2.2.1]
  · linarith [h3.1, h4.2.1]

/-- Measurability of `ω ↦ counterexAction γ (Q ω)` from coordinate measurability of `Q`. -/
lemma measurable_counterexAction_comp {Ω : Type*} {m : MeasurableSpace Ω}
    (γ : ℝ) {Q : Ω → StateAction Unit (fun _ ↦ Bool) → ℝ}
    (hQ : ∀ z, Measurable[m] (fun ω ↦ Q ω z)) :
    Measurable[m] (fun ω ↦ counterexAction γ (Q ω)) := by
  classical
  let : MeasurableSpace Ω := m
  have hpair : Measurable (fun ω ↦ (Q ω ⟨(), false⟩, Q ω ⟨(), true⟩)) :=
    (hQ ⟨(), false⟩).prodMk (hQ ⟨(), true⟩)
  have hset : MeasurableSet {ω | (Q ω ⟨(), false⟩, Q ω ⟨(), true⟩) ∈ zone1 γ ∪ zone3 γ} :=
    ((measurableSet_zone1 γ).union (measurableSet_zone3 γ)).preimage hpair
  have hfn : (fun ω ↦ counterexAction γ (Q ω)) =
      fun ω ↦ if (Q ω ⟨(), false⟩, Q ω ⟨(), true⟩) ∈ zone1 γ ∪ zone3 γ then false else true := by
    funext ω
    split_ifs with hmem
    · exact counterexAction_eq_false hmem
    · exact (counterexAction_eq_true_iff γ (Q ω)).2 hmem
  rw [hfn]
  exact Measurable.ite hset measurable_const measurable_const

/-- Deterministic episode path in `counterexMDP` starting at action `a₀` and following policy
`counterexPi b`: step `0` is `(a₀, 0)`, step `1` is `(b, r(a₀))`, and step `t + 2` is `(b, r(b))`.
-/
def counterexDetPath (a₀ b : Bool) : EpisodePath Unit (fun _ ↦ Bool)
  | 0 => (⟨(), a₀⟩, 0)
  | 1 => (⟨(), b⟩, if a₀ then 1 else 0)
  | _ + 2 => (⟨(), b⟩, if b then 1 else 0)

/-- Evaluation of `counterexDetPath` at step `0`. -/
@[simp] lemma counterexDetPath_zero (a₀ b : Bool) :
    counterexDetPath a₀ b 0 = (⟨(), a₀⟩, 0) := by rfl

/-- Evaluation of `counterexDetPath` at step `1`. -/
@[simp] lemma counterexDetPath_one (a₀ b : Bool) :
    counterexDetPath a₀ b 1 = (⟨(), b⟩, if a₀ then 1 else 0) := by rfl

/-- Evaluation of `counterexDetPath` at step `t + 2`. -/
@[simp] lemma counterexDetPath_succ_succ (a₀ b : Bool) (t : ℕ) :
    counterexDetPath a₀ b (t + 2) = (⟨(), b⟩, if b then 1 else 0) := by rfl

/-- First-visit time of `((), a₀)` along `counterexDetPath a₀ b` is `0`. -/
lemma firstVisitTime_counterexDetPath_init (a₀ b : Bool) :
    firstVisitTime ⟨(), a₀⟩ (counterexDetPath a₀ b) = 0 :=
  (firstVisitTime_eq_zero_iff _ _).2 (by rfl)

/-- First-visit return of `((), false)` along `counterexDetPath false true` is `γ / (1 - γ)`. -/
lemma firstVisitReturn_counterexDetPath_false_true (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).firstVisitReturn ⟨(), false⟩ (counterexDetPath false true) =
      γ / (1 - γ) := by
  rw [(counterexMDP γ hγ0 hγ1).firstVisitReturn_of_eq_coe_eq_tsum
    (firstVisitTime_counterexDetPath_init false true)]
  have hsum : Summable (fun t : ℕ ↦ γ ^ t * (counterexDetPath false true (0 + t + 1)).2) := by
    have hg : Summable (fun t : ℕ ↦ γ ^ t) := summable_geometric_of_lt_one hγ0 hγ1
    refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_) hg
    · cases t with
      | zero => simp
      | succ n => simp [pow_nonneg hγ0]
    · cases t with
      | zero => simp
      | succ n => simp
  rw [counterexMDP_γ, hsum.tsum_eq_zero_add]
  simp only [pow_zero, zero_add, counterexDetPath_one, Bool.false_eq_true, ↓reduceIte, mul_zero]
  have htail : (∑' n : ℕ, γ ^ (n + 1) * (counterexDetPath false true (n + 1 + 1)).2) =
      γ * ∑' n : ℕ, γ ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp [pow_succ']
  rw [htail, tsum_geometric_of_lt_one hγ0 hγ1]
  ring

/-- First-visit return of `((), true)` along `counterexDetPath true false` is `1`. -/
lemma firstVisitReturn_counterexDetPath_true_false (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).firstVisitReturn ⟨(), true⟩ (counterexDetPath true false) = 1 := by
  rw [(counterexMDP γ hγ0 hγ1).firstVisitReturn_of_eq_coe_eq_tsum
    (firstVisitTime_counterexDetPath_init true false)]
  rw [counterexMDP_γ, tsum_eq_single 0]
  · simp
  · intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp

/-- First-visit return of `((), false)` along `counterexDetPath false false` is `0`. -/
lemma firstVisitReturn_counterexDetPath_false_false (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).firstVisitReturn ⟨(), false⟩ (counterexDetPath false false) = 0 := by
  rw [(counterexMDP γ hγ0 hγ1).firstVisitReturn_of_eq_coe_eq_tsum
    (firstVisitTime_counterexDetPath_init false false)]
  have h0 : ∀ t : ℕ, (counterexMDP γ hγ0 hγ1).γ ^ t *
      (counterexDetPath false false (0 + t + 1)).2 = 0 := fun t ↦ by
    cases t <;> simp
  simp_rw [h0]
  simp

/-- First-visit return of `((), true)` along `counterexDetPath true true` is `1 / (1 - γ)`. -/
lemma firstVisitReturn_counterexDetPath_true_true (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (counterexMDP γ hγ0 hγ1).firstVisitReturn ⟨(), true⟩ (counterexDetPath true true) =
      1 / (1 - γ) := by
  rw [(counterexMDP γ hγ0 hγ1).firstVisitReturn_of_eq_coe_eq_tsum
    (firstVisitTime_counterexDetPath_init true true)]
  have h1 : ∀ t : ℕ, (counterexMDP γ hγ0 hγ1).γ ^ t *
      (counterexDetPath true true (0 + t + 1)).2 = γ ^ t := fun t ↦ by
    cases t <;> simp
  simp_rw [h1]
  rw [tsum_geometric_of_lt_one hγ0 hγ1, one_div]

/-- State triple `(Q, prevL0, prevL1)` carried by the counterexample recursion: `Q` is the current
Q-estimate $\hat Q^k$, and `prevL0`, `prevL1` are the cumulative counts of prior steps choosing
actions `false` and `true` strictly before step `k`. -/
structure CounterexState where
  /-- Current Q-table estimate. -/
  Q : StateAction Unit (fun _ ↦ Bool) → ℝ
  /-- Number of prior steps with `counterexAction = false`. -/
  prevL0 : ℕ
  /-- Number of prior steps with `counterexAction = true`. -/
  prevL1 : ℕ

/-- Cumulative step count $L_k(a)$ after including step `k` from state `st`. -/
def CounterexState.countAt (γ : ℝ) (st : CounterexState) (a : Bool) : ℕ :=
  match a with
  | false => st.prevL0 + if counterexAction γ st.Q = false then 1 else 0
  | true => st.prevL1 + if counterexAction γ st.Q = true then 1 else 0

/-- Evaluation of `CounterexState.countAt` at action `false`. -/
@[simp] lemma CounterexState.countAt_false (γ : ℝ) (st : CounterexState) :
    st.countAt γ false = st.prevL0 + if counterexAction γ st.Q = false then 1 else 0 := by rfl

/-- Evaluation of `CounterexState.countAt` at action `true`. -/
@[simp] lemma CounterexState.countAt_true (γ : ℝ) (st : CounterexState) :
    st.countAt γ true = st.prevL1 + if counterexAction γ st.Q = true then 1 else 0 := by rfl

/-- Step size $\alpha_k(e, a)$ determined by state `st` and constant `q`. -/
def CounterexState.stepSize (γ : ℝ) (q : ℚ) (st : CounterexState)
    (z : StateAction Unit (fun _ ↦ Bool)) : ℝ :=
  if z.2 = counterexAction γ st.Q then
    (q : ℝ) / (1 + (st.countAt γ z.2 : ℝ))
  else
    0

/-- Evaluation of `CounterexState.stepSize`. -/
lemma CounterexState.stepSize_apply (γ : ℝ) (q : ℚ) (st : CounterexState)
    (z : StateAction Unit (fun _ ↦ Bool)) :
    st.stepSize γ q z =
      if z.2 = counterexAction γ st.Q then (q : ℝ) / (1 + (st.countAt γ z.2 : ℝ)) else 0 := by rfl

/-- One first-visit Monte-Carlo update step on `CounterexState` given episode `w`. -/
def CounterexState.update (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (st : CounterexState) (w : EpisodePath Unit (fun _ ↦ Bool)) : CounterexState where
  Q := fun z ↦
    let a := st.stepSize γ q z
    let ind : ℝ := if firstVisitTime z w ≠ ⊤ then 1 else 0
    (1 - a * ind) * st.Q z + a * ind * (counterexMDP γ hγ0 hγ1).firstVisitReturn z w
  prevL0 := st.countAt γ false
  prevL1 := st.countAt γ true

/-- Updated Q-table of `CounterexState.update`. -/
@[simp] lemma CounterexState.update_Q (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (st : CounterexState) (w : EpisodePath Unit (fun _ ↦ Bool))
    (z : StateAction Unit (fun _ ↦ Bool)) :
    (st.update γ hγ0 hγ1 q w).Q z =
      (1 - st.stepSize γ q z * (if firstVisitTime z w ≠ ⊤ then (1 : ℝ) else 0)) * st.Q z +
        st.stepSize γ q z * (if firstVisitTime z w ≠ ⊤ then (1 : ℝ) else 0) *
          (counterexMDP γ hγ0 hγ1).firstVisitReturn z w := by rfl

/-- Updated `prevL0` field of `CounterexState.update`. -/
@[simp] lemma CounterexState.update_prevL0 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (st : CounterexState) (w : EpisodePath Unit (fun _ ↦ Bool)) :
    (st.update γ hγ0 hγ1 q w).prevL0 = st.countAt γ false := by rfl

/-- Updated `prevL1` field of `CounterexState.update`. -/
@[simp] lemma CounterexState.update_prevL1 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (st : CounterexState) (w : EpisodePath Unit (fun _ ↦ Bool)) :
    (st.update γ hγ0 hγ1 q w).prevL1 = st.countAt γ true := by rfl

/-- Deterministic policy action chosen by `epsGreedyPolicy 0 Q`: `true` if `u < v`, else `false`. -/
def counterexGreedyAct (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) : Bool :=
  by
    classical
    exact if Q ⟨(), false⟩ < Q ⟨(), true⟩ then true else false

/-- Characterization of when `counterexGreedyAct Q = true`. -/
lemma counterexGreedyAct_eq_true_iff (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) :
    counterexGreedyAct Q = true ↔ Q ⟨(), false⟩ < Q ⟨(), true⟩ := by
  classical
  simp [counterexGreedyAct]

/-- Characterization of when `counterexGreedyAct Q = false`. -/
lemma counterexGreedyAct_eq_false_iff (Q : StateAction Unit (fun _ ↦ Bool) → ℝ) :
    counterexGreedyAct Q = false ↔ Q ⟨(), true⟩ ≤ Q ⟨(), false⟩ := by
  classical
  simp [counterexGreedyAct, not_lt]

/-- Deterministic first-visit Monte-Carlo state sequence starting from `q0 = (u₀, v₀)`. -/
def detCounterexState (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    ℕ → CounterexState
  | 0 => ⟨fun z ↦ if z.2 then v₀ else u₀, 0, 0⟩
  | k + 1 =>
    let st := detCounterexState γ hγ0 hγ1 q u₀ v₀ k
    st.update γ hγ0 hγ1 q (counterexDetPath (counterexAction γ st.Q) (counterexGreedyAct st.Q))

/-- Initial state of `detCounterexState`. -/
@[simp] lemma detCounterexState_zero (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    detCounterexState γ hγ0 hγ1 q u₀ v₀ 0 = ⟨fun z ↦ if z.2 then v₀ else u₀, 0, 0⟩ := by rfl

/-- Recursive step of `detCounterexState`. -/
@[simp] lemma detCounterexState_succ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ)
    (k : ℕ) :
    detCounterexState γ hγ0 hγ1 q u₀ v₀ (k + 1) =
      (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).update γ hγ0 hγ1 q
        (counterexDetPath
          (counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q)
          (counterexGreedyAct (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q)) := by rfl

/-- Deterministic episode path at step `k`. -/
def detCounterexEp (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) :
    EpisodePath Unit (fun _ ↦ Bool) :=
  let st := detCounterexState γ hγ0 hγ1 q u₀ v₀ k
  counterexDetPath (counterexAction γ st.Q) (counterexGreedyAct st.Q)

/-- Definitional evaluation of `detCounterexEp`. -/
lemma detCounterexEp_def (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) :
    detCounterexEp γ hγ0 hγ1 q u₀ v₀ k =
      counterexDetPath
        (counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q)
        (counterexGreedyAct (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q) := by rfl

/-- Shorthand for the deterministic coordinate `u_k = Q_k((), false)`. -/
def detU (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) : ℝ :=
  (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q ⟨(), false⟩

/-- Definitional evaluation of `detU`. -/
lemma detU_def (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) :
    detU γ hγ0 hγ1 q u₀ v₀ k = (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q ⟨(), false⟩ := by rfl

/-- Initial value of `detU`. -/
@[simp] lemma detU_zero (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    detU γ hγ0 hγ1 q u₀ v₀ 0 = u₀ := by rfl

/-- Shorthand for the deterministic coordinate `v_k = Q_k((), true)`. -/
def detV (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) : ℝ :=
  (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q ⟨(), true⟩

/-- Definitional evaluation of `detV`. -/
lemma detV_def (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) :
    detV γ hγ0 hγ1 q u₀ v₀ k = (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).Q ⟨(), true⟩ := by rfl

/-- Initial value of `detV`. -/
@[simp] lemma detV_zero (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) :
    detV γ hγ0 hγ1 q u₀ v₀ 0 = v₀ := by rfl

/-- Shorthand for the deterministic count `L_k(a)`. -/
def detL (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) (a : Bool) : ℕ :=
  (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).countAt γ a

/-- Definitional evaluation of `detL`. -/
lemma detL_def (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) (a : Bool) :
    detL γ hγ0 hγ1 q u₀ v₀ k a = (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).countAt γ a := by rfl

private lemma detCounterexState_prevL_eq_sum (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ)
    (u₀ v₀ : ℝ) (k : ℕ) :
    (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).prevL0 =
      ∑ i ∈ Finset.range k,
        (if counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ i).Q = false then 1 else 0) ∧
    (detCounterexState γ hγ0 hγ1 q u₀ v₀ k).prevL1 =
      ∑ i ∈ Finset.range k,
        (if counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ i).Q = true then 1 else 0) := by
  induction k with
  | zero => simp [detCounterexState_zero]
  | succ k ih =>
    constructor
    · rw [Finset.sum_range_succ, detCounterexState_succ, CounterexState.update_prevL0,
        CounterexState.countAt_false, ih.1]
    · rw [Finset.sum_range_succ, detCounterexState_succ, CounterexState.update_prevL1,
        CounterexState.countAt_true, ih.2]

/-- Exact sum formula for `detL k a`. -/
lemma detL_eq_sum (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ℚ) (u₀ v₀ : ℝ) (k : ℕ) (a : Bool) :
    detL γ hγ0 hγ1 q u₀ v₀ k a =
      ∑ i ∈ Finset.range (k + 1),
        if counterexAction γ (detCounterexState γ hγ0 hγ1 q u₀ v₀ i).Q = a then 1 else 0 := by
  have hprev := detCounterexState_prevL_eq_sum γ hγ0 hγ1 q u₀ v₀ k
  rw [detL_def, Finset.sum_range_succ]
  cases a with
  | false =>
    rw [CounterexState.countAt_false, hprev.1]
  | true =>
    rw [CounterexState.countAt_true, hprev.2]

/-- Divergence of the shifted harmonic partial sums `∑_{j < m} 1 / (N + j)`. -/
lemma exists_shifted_harmonic_gt (N : ℕ) (hN : 0 < N) (B : ℝ) :
    ∃ m : ℕ, B < ∑ j ∈ Finset.range m, (1 : ℝ) / ((N : ℝ) + j) := by
  by_contra h
  push Not at h
  have hsum : Summable (fun j : ℕ ↦ (1 : ℝ) / ((N : ℝ) + j)) := by
    refine summable_of_sum_range_le (fun j ↦ by positivity) (c := B) h
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    refine (summable_nat_add_iff N).1 ?_
    refine hsum.congr fun j ↦ ?_
    push_cast
    ring
  exact Real.not_summable_one_div_natCast hnat

/-- Single-step transition from `zone1`: `(u_{k+1}, v_{k+1}) ∈ zone1 ∪ zone2` with
`u_{k+1} ∈ counterexDenseSet γ`, `v_{k+1} ∉ counterexDenseSet γ`, and exact coordinate updates. -/
lemma det_step_zone1 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_quarter : (q : ℝ) < 1 / 4)
    {u₀ v₀ : ℝ} {k : ℕ}
    (hz : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone1 γ)
    (huH : detU γ (by linarith) hγ_hi q u₀ v₀ k ∈ counterexDenseSet γ)
    (hvH : detV γ (by linarith) hγ_hi q u₀ v₀ k ∉ counterexDenseSet γ) :
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) =
      detU γ (by linarith) hγ_hi q u₀ v₀ k +
        ((q : ℝ) / (1 + (detL γ (by linarith) hγ_hi q u₀ v₀ k false : ℝ))) *
          (γ / (1 - γ) - detU γ (by linarith) hγ_hi q u₀ v₀ k) ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) = detV γ (by linarith) hγ_hi q u₀ v₀ k ∧
    (detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1), detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1)) ∈
      zone1 γ ∪ zone2 γ ∧
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
  have hγ0 : 0 ≤ γ := by linarith
  set st := detCounterexState γ hγ0 hγ_hi q u₀ v₀ k
  have hact : counterexAction γ st.Q = false := counterexAction_eq_false (Or.inl hz)
  have hgr : counterexGreedyAct st.Q = true :=
    (counterexGreedyAct_eq_true_iff st.Q).2 hz.2.1
  have hLpos : 1 ≤ detL γ hγ0 hγ_hi q u₀ v₀ k false := by
    simp [detL_def, CounterexState.countAt_false, st, hact]
  set c : ℚ := q / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℚ))
  have hc_cast : (c : ℝ) = (q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ)) := by
    simp [c]
  have hden_ge : (2 : ℝ) ≤ 1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ) := by
    have : (1 : ℝ) ≤ (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ) := by exact_mod_cast hLpos
    linarith
  have hc_pos : 0 < (c : ℝ) := by rw [hc_cast]; positivity
  have hc_lt_q : (c : ℝ) < (q : ℝ) := by
    rw [hc_cast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hc_lt_one : (c : ℝ) < 1 := by linarith
  have hvis0 : firstVisitTime ⟨(), false⟩ (counterexDetPath false true) ≠ ⊤ := by
    rw [firstVisitTime_counterexDetPath_init]
    exact WithTop.coe_ne_top
  have hind0 : (if firstVisitTime ⟨(), false⟩ (counterexDetPath false true) ≠ ⊤
      then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hvis0 h
  have hu_eq : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
      detU γ hγ0 hγ_hi q u₀ v₀ k +
        ((q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ))) *
          (γ / (1 - γ) - detU γ hγ0 hγ_hi q u₀ v₀ k) := by
    simp only [detU_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact, hgr, detL_def, ↓reduceIte, hind0, mul_one,
      firstVisitReturn_counterexDetPath_false_true γ hγ0 hγ_hi]
    ring
  have hv_eq : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) = detV γ hγ0 hγ_hi q u₀ v₀ k := by
    simp [detV_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact]
  have hu_mem : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ := by
    have hrew : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
        ((1 - c : ℚ) : ℝ) * detU γ hγ0 hγ_hi q u₀ v₀ k + (c : ℝ) * (γ / (1 - γ)) := by
      rw [hu_eq, ← hc_cast]; push_cast; ring
    rw [hrew]
    exact counterexDenseSet_affine_mem huH (1 - c) c
  have hv_not : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := hv_eq ▸ hvH
  have hne : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ≠ detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) := fun h ↦
    hv_not (h ▸ hu_mem)
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have hu_lt_mid : detU γ hγ0 hγ_hi q u₀ v₀ k < (1 + 2 * γ) / (4 * (1 - γ)) :=
    lt_trans hz.2.1 hz.2.2.2
  have hdiff_pos : 0 < γ / (1 - γ) - detU γ hγ0 hγ_hi q u₀ v₀ k := by
    linarith [ht.2.2.2.1]
  have hu_gt_one : 1 < detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
    rw [hu_eq, ← hc_cast]
    nlinarith [hz.1]
  have hu_lt_hi : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) < γ / (1 - γ) := by
    have h1m : 0 < 1 - γ := by linarith
    have hdiff_lt : γ / (1 - γ) - detU γ hγ0 hγ_hi q u₀ v₀ k < (2 * γ - 1) / (1 - γ) := by
      have : γ / (1 - γ) - 1 = (2 * γ - 1) / (1 - γ) := by field_simp [h1m.ne']; ring
      linarith [hz.1]
    have hq_step : (1 + 2 * γ) / (4 * (1 - γ)) + (q : ℝ) * ((2 * γ - 1) / (1 - γ)) <
        γ / (1 - γ) := by
      have h2g : 0 < (2 * γ - 1) / (1 - γ) := div_pos (by linarith) h1m
      have hquarter : (1 + 2 * γ) / (4 * (1 - γ)) + (1 / 4 : ℝ) * ((2 * γ - 1) / (1 - γ)) =
          γ / (1 - γ) := by
        field_simp [h1m.ne']; ring
      nlinarith
    rw [hu_eq, ← hc_cast]
    nlinarith
  refine ⟨hu_eq, hv_eq, ?_, hu_mem, hv_not⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hu_gt_one, hlt, hv_eq ▸ hz.2.2.1, hv_eq ▸ hz.2.2.2⟩
  · exact Or.inr ⟨hgt, hu_lt_hi, hv_eq ▸ hz.2.2.1, hv_eq ▸ hz.2.2.2⟩

/-- Single-step transition from `zone2`: `(u_{k+1}, v_{k+1}) ∈ zone2 ∪ zone3` with
`u_{k+1} ∈ counterexDenseSet γ`, `v_{k+1} ∉ counterexDenseSet γ`, and exact coordinate updates. -/
lemma det_step_zone2 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_sub : (q : ℝ) < γ - 1 / 2)
    {u₀ v₀ : ℝ} {k : ℕ}
    (hz : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone2 γ)
    (huH : detU γ (by linarith) hγ_hi q u₀ v₀ k ∈ counterexDenseSet γ)
    (hvH : detV γ (by linarith) hγ_hi q u₀ v₀ k ∉ counterexDenseSet γ) :
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) = detU γ (by linarith) hγ_hi q u₀ v₀ k ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) =
      detV γ (by linarith) hγ_hi q u₀ v₀ k -
        ((q : ℝ) / (1 + (detL γ (by linarith) hγ_hi q u₀ v₀ k true : ℝ))) *
          (detV γ (by linarith) hγ_hi q u₀ v₀ k - 1) ∧
    (detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1), detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1)) ∈
      zone2 γ ∪ zone3 γ ∧
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
  have hγ0 : 0 ≤ γ := by linarith
  set st := detCounterexState γ hγ0 hγ_hi q u₀ v₀ k
  have hact : counterexAction γ st.Q = true := counterexAction_eq_true (Or.inl hz)
  have hgr : counterexGreedyAct st.Q = false :=
    (counterexGreedyAct_eq_false_iff st.Q).2 hz.1.le
  have hLpos : 1 ≤ detL γ hγ0 hγ_hi q u₀ v₀ k true := by
    simp [detL_def, CounterexState.countAt_true, st, hact]
  set c : ℚ := q / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℚ))
  have hc_cast : (c : ℝ) = (q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ)) := by
    simp [c]
  have hden_ge : (2 : ℝ) ≤ 1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ) := by
    have : (1 : ℝ) ≤ (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ) := by exact_mod_cast hLpos
    linarith
  have hc_pos : 0 < (c : ℝ) := by rw [hc_cast]; positivity
  have hc_lt_q : (c : ℝ) < (q : ℝ) := by
    rw [hc_cast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hc_lt_one : (c : ℝ) < 1 := by linarith
  have h1c_ne : (1 - c : ℚ) ≠ 0 := by
    intro h
    have : ((1 - c : ℚ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this
    linarith
  have hvis1 : firstVisitTime ⟨(), true⟩ (counterexDetPath true false) ≠ ⊤ := by
    rw [firstVisitTime_counterexDetPath_init]
    exact WithTop.coe_ne_top
  have hind1 : (if firstVisitTime ⟨(), true⟩ (counterexDetPath true false) ≠ ⊤
      then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hvis1 h
  have hu_eq : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) = detU γ hγ0 hγ_hi q u₀ v₀ k := by
    simp [detU_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact]
  have hv_eq : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
      detV γ hγ0 hγ_hi q u₀ v₀ k -
        ((q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ))) *
          (detV γ hγ0 hγ_hi q u₀ v₀ k - 1) := by
    simp only [detV_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact, hgr, detL_def, ↓reduceIte, hind1, mul_one,
      firstVisitReturn_counterexDetPath_true_false γ hγ0 hγ_hi]
    ring
  have hu_mem : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ := hu_eq ▸ huH
  have hv_not : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
    have hrew : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
        ((1 - c : ℚ) : ℝ) * detV γ hγ0 hγ_hi q u₀ v₀ k + (c : ℝ) + ((0 : ℚ) : ℝ) / (1 - γ) := by
      rw [hv_eq, ← hc_cast]; push_cast; ring
    rw [hrew]
    exact counterexDenseSet_affine_notMem hvH h1c_ne c 0
  have hv_ne_mid : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ≠ 1 / (2 * (1 - γ)) := fun h ↦
    hv_not (h ▸ half_div_one_sub_mem_counterexDenseSet γ)
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have hv_gt_one : 1 < detV γ hγ0 hγ_hi q u₀ v₀ k := lt_trans (lt_trans ht.1 ht.2.1) hz.2.2.1
  have hv_dec : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) < detV γ hγ0 hγ_hi q u₀ v₀ k := by
    rw [hv_eq, ← hc_cast]
    nlinarith
  have hv_gt_lo : (3 - 2 * γ) / (4 * (1 - γ)) < detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
    have h1m : 0 < 1 - γ := by linarith
    have h1 : (1 - (q : ℝ)) * detV γ hγ0 hγ_hi q u₀ v₀ k <
        detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
      rw [hv_eq, ← hc_cast]
      nlinarith
    have h2 : (1 - (q : ℝ)) / (2 * (1 - γ)) < (1 - (q : ℝ)) * detV γ hγ0 hγ_hi q u₀ v₀ k := by
      have : 0 < 1 - (q : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_left hz.2.2.1 this
      linarith [show (1 - (q : ℝ)) * (1 / (2 * (1 - γ))) = (1 - (q : ℝ)) / (2 * (1 - γ)) by ring]
    have h3 : (3 - 2 * γ) / (4 * (1 - γ)) < (1 - (q : ℝ)) / (2 * (1 - γ)) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 4 * (1 - γ)) (by linarith : 0 < 2 * (1 - γ))]
      nlinarith
    linarith
  refine ⟨hu_eq, hv_eq, ?_, hu_mem, hv_not⟩
  rcases lt_or_gt_of_ne hv_ne_mid with hlt | hgt
  · exact Or.inr ⟨lt_trans hv_dec (hu_eq ▸ hz.1), hu_eq ▸ hz.2.1, hv_gt_lo, hlt⟩
  · exact Or.inl ⟨lt_trans hv_dec (hu_eq ▸ hz.1), hu_eq ▸ hz.2.1, hgt,
      lt_trans hv_dec hz.2.2.2⟩

/-- Single-step transition from `zone3`: `(u_{k+1}, v_{k+1}) ∈ zone3 ∪ zone4` with
`u_{k+1} ∈ counterexDenseSet γ`, `v_{k+1} ∉ counterexDenseSet γ`, and exact coordinate updates. -/
lemma det_step_zone3 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_frac : (q : ℝ) < (2 * γ - 1) / (3 - 2 * γ))
    {u₀ v₀ : ℝ} {k : ℕ}
    (hz : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone3 γ)
    (huH : detU γ (by linarith) hγ_hi q u₀ v₀ k ∈ counterexDenseSet γ)
    (hvH : detV γ (by linarith) hγ_hi q u₀ v₀ k ∉ counterexDenseSet γ) :
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) =
      detU γ (by linarith) hγ_hi q u₀ v₀ k -
        ((q : ℝ) / (1 + (detL γ (by linarith) hγ_hi q u₀ v₀ k false : ℝ))) *
          detU γ (by linarith) hγ_hi q u₀ v₀ k ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) = detV γ (by linarith) hγ_hi q u₀ v₀ k ∧
    (detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1), detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1)) ∈
      zone3 γ ∪ zone4 γ ∧
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
  have hγ0 : 0 ≤ γ := by linarith
  set st := detCounterexState γ hγ0 hγ_hi q u₀ v₀ k
  have hact : counterexAction γ st.Q = false := counterexAction_eq_false (Or.inr hz)
  have hgr : counterexGreedyAct st.Q = false :=
    (counterexGreedyAct_eq_false_iff st.Q).2 hz.1.le
  have hLpos : 1 ≤ detL γ hγ0 hγ_hi q u₀ v₀ k false := by
    simp [detL_def, CounterexState.countAt_false, st, hact]
  set c : ℚ := q / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℚ))
  have hc_cast : (c : ℝ) = (q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ)) := by
    simp [c]
  have hden_ge : (2 : ℝ) ≤ 1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ) := by
    have : (1 : ℝ) ≤ (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ) := by exact_mod_cast hLpos
    linarith
  have hc_pos : 0 < (c : ℝ) := by rw [hc_cast]; positivity
  have hc_lt_q : (c : ℝ) < (q : ℝ) := by
    rw [hc_cast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hvis0 : firstVisitTime ⟨(), false⟩ (counterexDetPath false false) ≠ ⊤ := by
    rw [firstVisitTime_counterexDetPath_init]
    exact WithTop.coe_ne_top
  have hind0 : (if firstVisitTime ⟨(), false⟩ (counterexDetPath false false) ≠ ⊤
      then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hvis0 h
  have hu_eq : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
      detU γ hγ0 hγ_hi q u₀ v₀ k -
        ((q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k false : ℝ))) *
          detU γ hγ0 hγ_hi q u₀ v₀ k := by
    simp only [detU_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact, hgr, detL_def, ↓reduceIte, hind0, mul_one,
      firstVisitReturn_counterexDetPath_false_false γ hγ0 hγ_hi, mul_zero, add_zero]
    ring
  have hv_eq : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) = detV γ hγ0 hγ_hi q u₀ v₀ k := by
    simp [detV_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact]
  have hu_mem : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ := by
    have hrew : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
        ((1 - c : ℚ) : ℝ) * detU γ hγ0 hγ_hi q u₀ v₀ k + ((0 : ℚ) : ℝ) * (γ / (1 - γ)) := by
      rw [hu_eq, ← hc_cast]; push_cast; ring
    rw [hrew]
    exact counterexDenseSet_affine_mem huH (1 - c) 0
  have hv_not : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := hv_eq ▸ hvH
  have hne : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ≠ detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) := fun h ↦
    hv_not (h ▸ hu_mem)
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have hu_gt_lo : (3 - 2 * γ) / (4 * (1 - γ)) < detU γ hγ0 hγ_hi q u₀ v₀ k :=
    lt_trans hz.2.2.1 hz.1
  have hu_pos : 0 < detU γ hγ0 hγ_hi q u₀ v₀ k := lt_trans (lt_trans zero_lt_one ht.1) hu_gt_lo
  have hu_dec : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) < detU γ hγ0 hγ_hi q u₀ v₀ k := by
    rw [hu_eq, ← hc_cast]
    nlinarith
  have hu_gt_one : 1 < detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
    have h32_pos : 0 < 3 - 2 * γ := by linarith
    have h1m : 0 < 1 - γ := by linarith
    have h1q : (4 * (1 - γ)) / (3 - 2 * γ) < 1 - (q : ℝ) := by
      have hq' : (q : ℝ) * (3 - 2 * γ) < 2 * γ - 1 := (lt_div_iff₀ h32_pos).1 hq_frac
      rw [div_lt_iff₀ h32_pos]
      linarith
    have h1q_pos : 0 < 1 - (q : ℝ) := lt_trans (by positivity) h1q
    have hstep1 : (1 - (q : ℝ)) * detU γ hγ0 hγ_hi q u₀ v₀ k <
        detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
      rw [hu_eq, ← hc_cast]
      nlinarith
    have hstep2 : (1 - (q : ℝ)) * ((3 - 2 * γ) / (4 * (1 - γ))) <
        (1 - (q : ℝ)) * detU γ hγ0 hγ_hi q u₀ v₀ k :=
      mul_lt_mul_of_pos_left hu_gt_lo h1q_pos
    have hstep3 : 1 < (1 - (q : ℝ)) * ((3 - 2 * γ) / (4 * (1 - γ))) := by
      have hmul := mul_lt_mul_of_pos_right h1q (show 0 < (3 - 2 * γ) / (4 * (1 - γ)) by positivity)
      have hid : (4 * (1 - γ)) / (3 - 2 * γ) * ((3 - 2 * γ) / (4 * (1 - γ))) = 1 := by
        rw [div_mul_div_cancel₀ h32_pos.ne', div_self (by linarith)]
      linarith
    linarith
  refine ⟨hu_eq, hv_eq, ?_, hu_mem, hv_not⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ⟨hu_gt_one, hlt, hv_eq ▸ hz.2.2.1, hv_eq ▸ hz.2.2.2⟩
  · exact Or.inl ⟨hgt, lt_trans hu_dec hz.2.1, hv_eq ▸ hz.2.2.1, hv_eq ▸ hz.2.2.2⟩

/-- Single-step transition from `zone4`: `(u_{k+1}, v_{k+1}) ∈ zone4 ∪ zone1` with
`u_{k+1} ∈ counterexDenseSet γ`, `v_{k+1} ∉ counterexDenseSet γ`, and exact coordinate updates. -/
lemma det_step_zone4 {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1)
    {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq_half : (q : ℝ) < γ / 2 - 1 / 4)
    {u₀ v₀ : ℝ} {k : ℕ}
    (hz : (detU γ (by linarith) hγ_hi q u₀ v₀ k, detV γ (by linarith) hγ_hi q u₀ v₀ k) ∈ zone4 γ)
    (huH : detU γ (by linarith) hγ_hi q u₀ v₀ k ∈ counterexDenseSet γ)
    (hvH : detV γ (by linarith) hγ_hi q u₀ v₀ k ∉ counterexDenseSet γ) :
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) = detU γ (by linarith) hγ_hi q u₀ v₀ k ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) =
      detV γ (by linarith) hγ_hi q u₀ v₀ k +
        ((q : ℝ) / (1 + (detL γ (by linarith) hγ_hi q u₀ v₀ k true : ℝ))) *
          (1 / (1 - γ) - detV γ (by linarith) hγ_hi q u₀ v₀ k) ∧
    (detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1), detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1)) ∈
      zone4 γ ∪ zone1 γ ∧
    detU γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ ∧
    detV γ (by linarith) hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
  have hγ0 : 0 ≤ γ := by linarith
  set st := detCounterexState γ hγ0 hγ_hi q u₀ v₀ k
  have hact : counterexAction γ st.Q = true := counterexAction_eq_true (Or.inr hz)
  have hgr : counterexGreedyAct st.Q = true :=
    (counterexGreedyAct_eq_true_iff st.Q).2 hz.2.1
  have hLpos : 1 ≤ detL γ hγ0 hγ_hi q u₀ v₀ k true := by
    simp [detL_def, CounterexState.countAt_true, st, hact]
  set c : ℚ := q / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℚ))
  have hc_cast : (c : ℝ) = (q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ)) := by
    simp [c]
  have hden_ge : (2 : ℝ) ≤ 1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ) := by
    have : (1 : ℝ) ≤ (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ) := by exact_mod_cast hLpos
    linarith
  have hc_pos : 0 < (c : ℝ) := by rw [hc_cast]; positivity
  have hc_lt_q : (c : ℝ) < (q : ℝ) := by
    rw [hc_cast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hc_lt_one : (c : ℝ) < 1 := by linarith
  have h1c_ne : (1 - c : ℚ) ≠ 0 := by
    intro h
    have : ((1 - c : ℚ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this
    linarith
  have hvis1 : firstVisitTime ⟨(), true⟩ (counterexDetPath true true) ≠ ⊤ := by
    rw [firstVisitTime_counterexDetPath_init]
    exact WithTop.coe_ne_top
  have hind1 : (if firstVisitTime ⟨(), true⟩ (counterexDetPath true true) ≠ ⊤
      then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hvis1 h
  have hu_eq : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) = detU γ hγ0 hγ_hi q u₀ v₀ k := by
    simp [detU_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact]
  have hv_eq : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
      detV γ hγ0 hγ_hi q u₀ v₀ k +
        ((q : ℝ) / (1 + (detL γ hγ0 hγ_hi q u₀ v₀ k true : ℝ))) *
          (1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ k) := by
    simp only [detV_def, detCounterexState_succ, CounterexState.update_Q,
      CounterexState.stepSize_apply, st, hact, hgr, detL_def, ↓reduceIte, hind1, mul_one,
      firstVisitReturn_counterexDetPath_true_true γ hγ0 hγ_hi]
    ring
  have hu_mem : detU γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∈ counterexDenseSet γ := hu_eq ▸ huH
  have hv_not : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ∉ counterexDenseSet γ := by
    have hrew : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) =
        ((1 - c : ℚ) : ℝ) * detV γ hγ0 hγ_hi q u₀ v₀ k + ((0 : ℚ) : ℝ) + (c : ℝ) / (1 - γ) := by
      rw [hv_eq, ← hc_cast]; push_cast; ring
    rw [hrew]
    exact counterexDenseSet_affine_notMem hvH h1c_ne 0 c
  have hv_ne_mid : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) ≠ 1 / (2 * (1 - γ)) := fun h ↦
    hv_not (h ▸ half_div_one_sub_mem_counterexDenseSet γ)
  have ht := zone_thresholds_lt hγ_lo hγ_hi
  have h1m : 0 < 1 - γ := by linarith
  have hdiff_pos : 0 < 1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ k := by
    have : 1 / (2 * (1 - γ)) < 1 / (1 - γ) := by linarith [ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]
    linarith [hz.2.2.2]
  have hv_inc : detV γ hγ0 hγ_hi q u₀ v₀ k < detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) := by
    rw [hv_eq, ← hc_cast]
    nlinarith
  have hv_lt_hi : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) < (1 + 2 * γ) / (4 * (1 - γ)) := by
    have hv_pos : 0 < detV γ hγ0 hγ_hi q u₀ v₀ k := lt_trans zero_lt_one (lt_trans hz.1 hz.2.1)
    have h1 : detV γ hγ0 hγ_hi q u₀ v₀ (k + 1) <
        detV γ hγ0 hγ_hi q u₀ v₀ k + (q : ℝ) * (1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ k) := by
      rw [hv_eq, ← hc_cast]
      nlinarith
    have h2 : detV γ hγ0 hγ_hi q u₀ v₀ k + (q : ℝ) * (1 / (1 - γ) - detV γ hγ0 hγ_hi q u₀ v₀ k) <
        1 / (2 * (1 - γ)) + (q : ℝ) / (1 - γ) := by
      have : (q : ℝ) * (1 / (1 - γ)) = (q : ℝ) / (1 - γ) := by ring
      nlinarith [hz.2.2.2]
    have h3 : 1 / (2 * (1 - γ)) + (q : ℝ) / (1 - γ) < (1 + 2 * γ) / (4 * (1 - γ)) := by
      have hsub : (1 + 2 * γ) / (4 * (1 - γ)) - 1 / (2 * (1 - γ)) =
          (2 * γ - 1) / (4 * (1 - γ)) := by
        field_simp [h1m.ne']; ring
      have hq' : (q : ℝ) / (1 - γ) < (2 * γ - 1) / (4 * (1 - γ)) := by
        rw [show (2 * γ - 1) / (4 * (1 - γ)) = (γ / 2 - 1 / 4) / (1 - γ) by
          field_simp [h1m.ne']; ring]
        exact div_lt_div_of_pos_right hq_half h1m
      linarith
    linarith
  refine ⟨hu_eq, hv_eq, ?_, hu_mem, hv_not⟩
  rcases lt_or_gt_of_ne hv_ne_mid with hlt | hgt
  · exact Or.inl ⟨hu_eq ▸ hz.1, lt_trans (hu_eq ▸ hz.2.1) hv_inc,
      lt_trans hz.2.2.1 hv_inc, hlt⟩
  · exact Or.inr ⟨hu_eq ▸ hz.1, lt_trans (hu_eq ▸ hz.2.1) hv_inc, hgt, hv_lt_hi⟩

end ZonesAndOrbit

end Papers.arxiv_2501_08800
