module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravani Boddepalli, Prathamesh Kothavale,
   "Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and
   Inventory Control Problems", arXiv:2511.02093 (v1), https://arxiv.org/abs/2511.02093v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Topology.Order.Compact

/-!
# Factored Hybrid Markov Decision Processes, Bellman Operators, and Action Discretization

This module develops the analytical foundation for factored hybrid-state and hybrid-action Markov
decision processes (HMDPs), finite-horizon Bellman value iteration, nonstationary policy
evaluation, and discrete-versus-continuous action space comparison.

States combine `n` boolean variables `Fin n → Bool` with `m` real continuous variables `Fin m → ℝ`.
Actions are indexed by a finite family `Fin p` of parameterized templates where each action
`k : Fin p` takes a continuous parameter vector in `Fin (paramDim k) → ℝ` (recovering purely
discrete actions when `paramDim k = 0`). Next-state boolean variables evolve independently
conditioned on the current state and chosen action via conditional probability functions, while
next-state continuous variables evolve deterministically conditioned on the current state, realized
next boolean state, and action via Dirac point-mass transition kernels. Immediate rewards take
values in `EReal` so infeasible state-action configurations carry reward `⊥` (`-∞`).

## Main declarations

* `Papers.arxiv_2511_02093.HybridState`, `Papers.arxiv_2511_02093.ActionChoice`, and
  `Papers.arxiv_2511_02093.FactoredHMDP`: hybrid state space, dependent action-parameter sum
  type, and pure data record for factored HMDPs, accompanied by `IsDiscreteAction` and
  `IsStochasticHMDP`.
* `Papers.arxiv_2511_02093.FactoredHMDP.jointBoolProb`,
  `Papers.arxiv_2511_02093.FactoredHMDP.contTransMeasure`, and
  `Papers.arxiv_2511_02093.FactoredHMDP.coordTransMeasure`: factored boolean product kernel and
  Dirac continuous transition measures, with normalization `sum_jointBoolProb_eq_one` and Dirac
  Bochner integration identities `integral_contTransMeasure` and `integral_coordTransMeasure`.
* `Papers.arxiv_2511_02093.FactoredHMDP.bellmanQ`,
  `Papers.arxiv_2511_02093.FactoredHMDP.bellmanBackup`,
  `Papers.arxiv_2511_02093.FactoredHMDP.valueIterFrom`, and
  `Papers.arxiv_2511_02093.FactoredHMDP.valueIter`: analytical state-action quality function,
  Bellman optimality backup, finite-horizon value iteration, integral bridge
  `bellmanQ_coe_eq_sum_integral`, and early-convergence stationarity `valueIter_eq_of_succ_eq`.
* `Papers.arxiv_2511_02093.FactoredHMDP.StagePolicy`,
  `Papers.arxiv_2511_02093.FactoredHMDP.policyStepEval`,
  `Papers.arxiv_2511_02093.FactoredHMDP.policyReturnFrom`,
  `Papers.arxiv_2511_02093.FactoredHMDP.policyReturn`, and
  `Papers.arxiv_2511_02093.FactoredHMDP.IsStageGreedy`: finite-horizon nonstationary policies and
  Bellman optimality theorems `policyReturn_le_valueIter` and
  `policyReturn_eq_valueIter_of_isStageGreedy`.
* `Papers.arxiv_2511_02093.FactoredHMDP.discBellmanBackup`,
  `Papers.arxiv_2511_02093.FactoredHMDP.discValueIter`,
  `Papers.arxiv_2511_02093.FactoredHMDP.compactRealValueIter`, and
  `Papers.arxiv_2511_02093.FactoredHMDP.discRealValueIter`: discretized action-grid Bellman
  backups, slice monotonicity (`discValueIter_mono_slices`), continuous upper bound
  (`discValueIter_le_valueIter`), discrete-action exactness
  (`discValueIter_eq_valueIter_of_discreteActions`), quantitative geometric error bound
  (`compactRealValueIter_sub_discRealValueIter_bounds`), and stochastic sanity witness
  (`benchmarkQuadraticHMDP`, `benchmarkQuadraticHMDP_coarse_lt_valueIter`).

## Source correspondence

* Factored HMDP state, action, DBN boolean CPF, Dirac continuous transition, reward, and
  finite-horizon objective (`arXiv:2511.02093v1`, Section 2.1 `\label{sec:HMDPs}`, Equation (2)
  `\label{eq:vfun_def}`): `HybridState`, `ActionChoice`, `FactoredHMDP`, `IsDiscreteAction`,
  `IsStochasticHMDP`, `jointBoolProb`, `contTransMeasure`, `coordTransMeasure`, `policyReturn`.
* Value iteration, $Q$-function regression integral/sum, continuous action maximization, greedy
  finite-horizon policy optimality, and early convergence termination (`arXiv:2511.02093v1`,
  Section 2.2 `\label{sec:soln}`, Equation (3) `\label{eq:qfun}`, Equation (4) `\label{eq:vfun}`,
  and Algorithm 1 `\label{alg:vi}` lines 19–20): `bellmanQ`, `bellmanQ_coe_eq_sum_integral`,
  `bellmanBackup`, `valueIterFrom`, `valueIter`, `valueIter_eq_of_succ_eq`,
  `policyReturn_le_valueIter`, `policyReturn_eq_valueIter_of_isStageGreedy`.
* Comparative analysis of discrete action slices versus continuous action spaces
  (`arXiv:2511.02093v1`, Abstract, Section 1, and Section 5 `\label{results}`):
  `discBellmanBackup`, `discValueIter`, `discValueIter_le_valueIter`, `discValueIter_mono_slices`,
  `discValueIter_eq_valueIter_of_discreteActions`, `compactRealValueIter`, `discRealValueIter`,
  `compactRealValueIter_sub_discRealValueIter_bounds`, `benchmarkQuadraticHMDP`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2511_02093

/-! ### Hybrid State Space and Factored HMDP Carrier -/

/-- Hybrid state space of `n` boolean variables and `m` continuous real variables. -/
abbrev HybridState (n m : ℕ) : Type := (Fin n → Bool) × (Fin m → ℝ)

/-- Unfolding identity for `HybridState`. -/
theorem hybridState_def (n m : ℕ) : HybridState n m = ((Fin n → Bool) × (Fin m → ℝ)) := rfl

/-- Dependent action choice pairing an action index `k : Fin p` with its parameter vector. -/
abbrev ActionChoice (p : ℕ) (paramDim : Fin p → ℕ) : Type := Σ k : Fin p, (Fin (paramDim k) → ℝ)

/-- Unfolding identity for `ActionChoice`. -/
theorem actionChoice_def (p : ℕ) (paramDim : Fin p → ℕ) :
    ActionChoice p paramDim = (Σ k : Fin p, (Fin (paramDim k) → ℝ)) := rfl

/-- Pure data specification of a factored hybrid Markov decision process with `n` boolean state
variables, `m` continuous state variables, and `p` parameterized action templates. Rewards take
values in `EReal` so infeasible states or transitions carry reward `⊥` (`-∞`). -/
@[ext]
structure FactoredHMDP (n m p : ℕ) where
  /-- Dimension of the continuous parameter vector associated with each action index `k`. -/
  paramDim : Fin p → ℕ
  /-- Conditional probability `P(b'_i = true | s, u)` for the `i`-th next boolean variable. -/
  boolCPF : Fin n → HybridState n m → ActionChoice p paramDim → ℝ
  /-- Deterministic post-action continuous state transition map conditioned on the current hybrid
  state, realized next boolean state vector, and chosen action. -/
  contTrans : HybridState n m → (Fin n → Bool) → ActionChoice p paramDim → (Fin m → ℝ)
  /-- Immediate extended-real reward `R(s, s', u)`. -/
  reward : HybridState n m → HybridState n m → ActionChoice p paramDim → EReal
  /-- Stage discount factor `γ`. -/
  discount : ℝ

namespace FactoredHMDP

variable {n m p : ℕ}

/-- Action `k` is purely discrete when its continuous parameter dimension equals zero. -/
def IsDiscreteAction (M : FactoredHMDP n m p) (k : Fin p) : Prop := M.paramDim k = 0

/-- Canonical empty parameter tuple associated with a discrete action `k`. -/
def IsDiscreteAction.defaultParam {M : FactoredHMDP n m p} {k : Fin p}
    (hk : M.IsDiscreteAction k) : Fin (M.paramDim k) → ℝ := fun i ↦ Fin.elim0 (Fin.cast hk i)

/-- Unfolding definition of `IsDiscreteAction.defaultParam`. -/
theorem IsDiscreteAction.defaultParam_def {M : FactoredHMDP n m p} {k : Fin p}
    (hk : M.IsDiscreteAction k) (i : Fin (M.paramDim k)) :
    hk.defaultParam i = Fin.elim0 (Fin.cast hk i) := rfl

/-- The parameter space of a discrete action is a subsingleton. -/
theorem IsDiscreteAction.subsingleton_param {M : FactoredHMDP n m p} {k : Fin p}
    (hk : M.IsDiscreteAction k) : Subsingleton (Fin (M.paramDim k) → ℝ) :=
  ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 (Fin.cast hk i)⟩

/-- Every parameter vector for a discrete action equals its canonical empty tuple. -/
theorem IsDiscreteAction.eq_defaultParam {M : FactoredHMDP n m p} {k : Fin p}
    (hk : M.IsDiscreteAction k) (y : Fin (M.paramDim k) → ℝ) : y = hk.defaultParam :=
  let _ := hk.subsingleton_param; Subsingleton.elim y hk.defaultParam

/-- Well-formedness predicate asserting that a `FactoredHMDP` has discount factor in `[0, 1]` and
boolean conditional probabilities in `[0, 1]`. -/
def IsStochasticHMDP (M : FactoredHMDP n m p) : Prop :=
  0 ≤ M.discount ∧ M.discount ≤ 1 ∧
    ∀ (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim),
      0 ≤ M.boolCPF i s u ∧ M.boolCPF i s u ≤ 1

namespace IsStochasticHMDP

/-- The discount factor of a stochastic HMDP is nonnegative. -/
theorem discount_nonneg {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP) : 0 ≤ M.discount := hM.1

/-- The discount factor of a stochastic HMDP is at most `1`. -/
theorem discount_le_one {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP) : M.discount ≤ 1 :=
  hM.2.1

/-- Each boolean conditional probability in a stochastic HMDP is nonnegative. -/
theorem boolCPF_nonneg {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim) :
    0 ≤ M.boolCPF i s u := (hM.2.2 i s u).1

/-- Each boolean conditional probability in a stochastic HMDP is at most `1`. -/
theorem boolCPF_le_one {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim) :
    M.boolCPF i s u ≤ 1 := (hM.2.2 i s u).2

/-- The complementary boolean conditional probability `1 - boolCPF` is nonnegative. -/
theorem one_sub_boolCPF_nonneg {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim) :
    0 ≤ 1 - M.boolCPF i s u := sub_nonneg.mpr (hM.boolCPF_le_one i s u)

/-- The complementary boolean conditional probability `1 - boolCPF` is at most `1`. -/
theorem one_sub_boolCPF_le_one {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim) :
    1 - M.boolCPF i s u ≤ 1 := sub_le_self 1 (hM.boolCPF_nonneg i s u)

end IsStochasticHMDP

/-! ### Factored DBN Boolean Kernel and Dirac Continuous Transition Kernel -/

/-- Factored joint transition probability over next-state boolean vectors `b' : Fin n → Bool`. -/
def jointBoolProb (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) (b' : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b' i then M.boolCPF i s u else 1 - M.boolCPF i s u

/-- Dirac transition measure on `Fin m → ℝ` induced by `M.contTrans s b' u`. -/
noncomputable def contTransMeasure (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.dirac (M.contTrans s b' u)

/-- Coordinatewise Dirac transition measure on `ℝ` for the `j`-th continuous state variable. -/
noncomputable def coordTransMeasure (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) (j : Fin m) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.dirac (M.contTrans s b' u j)

/-! ### Analytical Bellman Backup and Value Iteration -/

/-- Analytical state-action quality function evaluating action `k` and parameter `y` against `V`. -/
noncomputable def bellmanQ (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) : EReal :=
  ∑ b' : Fin n → Bool,
    (M.jointBoolProb s ⟨k, y⟩ b' : EReal) *
      (M.reward s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
        (M.discount : EReal) * V (b', M.contTrans s b' ⟨k, y⟩))

/-- Analytical one-step Bellman optimality backup over all actions `k` and parameters `y`. -/
noncomputable def bellmanBackup (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (s : HybridState n m) : EReal :=
  ⨆ k : Fin p, ⨆ y : Fin (M.paramDim k) → ℝ, M.bellmanQ V k s y

/-- Finite-horizon value iteration starting from terminal value function `V₀`. -/
noncomputable def valueIterFrom (M : FactoredHMDP n m p)
    (V₀ : HybridState n m → EReal) : ℕ → HybridState n m → EReal
  | 0 => V₀
  | h + 1 => M.bellmanBackup (M.valueIterFrom V₀ h)

/-- Standard finite-horizon value iteration initialized at `0`. -/
noncomputable def valueIter (M : FactoredHMDP n m p) : ℕ → HybridState n m → EReal :=
  M.valueIterFrom 0

/-! ### Finite-Horizon Nonstationary Policies -/

/-- Single-stage state-feedback policy mapping each hybrid state to an action choice. -/
abbrev StagePolicy (M : FactoredHMDP n m p) : Type :=
  HybridState n m → ActionChoice p M.paramDim

/-- One-step policy evaluation operator applying stage policy `π` against continuation value `V`. -/
noncomputable def policyStepEval (M : FactoredHMDP n m p) (π : M.StagePolicy)
    (V : HybridState n m → EReal) (s : HybridState n m) : EReal :=
  M.bellmanQ V (π s).1 s (π s).2

/-- Expected discounted return of an `H`-stage nonstationary policy tuple `polSeq` from `V₀`. -/
noncomputable def policyReturnFrom (M : FactoredHMDP n m p) (V₀ : HybridState n m → EReal) :
    ∀ (H : ℕ), (Fin H → M.StagePolicy) → HybridState n m → EReal
  | 0, _ => V₀
  | H + 1, polSeq =>
    M.policyStepEval (polSeq 0) (M.policyReturnFrom V₀ H (fun i ↦ polSeq i.succ))

/-- Expected discounted return of an `H`-stage nonstationary policy tuple `polSeq` from `0`. -/
noncomputable def policyReturn (M : FactoredHMDP n m p)
    (H : ℕ) (polSeq : Fin H → M.StagePolicy) : HybridState n m → EReal :=
  M.policyReturnFrom 0 H polSeq

/-- Stage policy `π` is greedy with respect to `V` if it attains `bellmanBackup V` everywhere. -/
def IsStageGreedy (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (π : M.StagePolicy) : Prop := ∀ s, M.policyStepEval π V s = M.bellmanBackup V s

/-! ### Discretized and Real-Valued Compact-Action Bellman Operators -/

/-- Discretized Bellman backup restricting each action `k` to a finite slice set `S k`. -/
noncomputable def discBellmanBackup (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V : HybridState n m → EReal) (s : HybridState n m) : EReal :=
  ⨆ k : Fin p, ⨆ y ∈ S k, M.bellmanQ V k s y

/-- Finite-horizon discretized value iteration starting from terminal value `V₀`. -/
noncomputable def discValueIterFrom (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V₀ : HybridState n m → EReal) : ℕ → HybridState n m → EReal
  | 0 => V₀
  | h + 1 => M.discBellmanBackup S (M.discValueIterFrom S V₀ h)

/-- Standard finite-horizon discretized value iteration initialized at `0`. -/
noncomputable def discValueIter (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) : ℕ → HybridState n m → EReal :=
  M.discValueIterFrom S 0

/-- Real-valued state-action quality function for real reward `r` and continuation value `V`. -/
def realBellmanQ (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (V : HybridState n m → ℝ) (k : Fin p) (s : HybridState n m)
    (y : Fin (M.paramDim k) → ℝ) : ℝ :=
  ∑ b' : Fin n → Bool,
    M.jointBoolProb s ⟨k, y⟩ b' *
      (r s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ + M.discount * V (b', M.contTrans s b' ⟨k, y⟩))

/-- Real-valued continuous-action Bellman backup over compact boxes `Set.Icc (yLo k) (yHi k)`. -/
noncomputable def compactRealBellmanBackup [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ)
    (V : HybridState n m → ℝ) (s : HybridState n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    sSup (M.realBellmanQ r V k s '' Set.Icc (yLo k) (yHi k))

/-- Real-valued finite-horizon value iteration over compact boxes `Set.Icc (yLo k) (yHi k)`. -/
noncomputable def compactRealValueIter [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ) : ℕ → HybridState n m → ℝ
  | 0 => 0
  | h + 1 => M.compactRealBellmanBackup r yLo yHi (M.compactRealValueIter r yLo yHi h)

/-- Real-valued discretized Bellman backup maximizing `realBellmanQ` over nonempty slices `S k`. -/
def discRealBellmanBackup [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (hSne : ∀ k, (S k).Nonempty)
    (V : HybridState n m → ℝ) (s : HybridState n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ (S k).sup' (hSne k) (M.realBellmanQ r V k s)

/-- Real-valued finite-horizon value iteration over nonempty finite action slices `S k`. -/
def discRealValueIter [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (hSne : ∀ k, (S k).Nonempty) :
    ℕ → HybridState n m → ℝ
  | 0 => 0
  | h + 1 => M.discRealBellmanBackup r S hSne (M.discRealValueIter r S hSne h)

end FactoredHMDP

export FactoredHMDP (IsDiscreteAction IsStochasticHMDP jointBoolProb contTransMeasure
  coordTransMeasure bellmanQ bellmanBackup valueIterFrom valueIter StagePolicy
  policyStepEval policyReturnFrom policyReturn IsStageGreedy discBellmanBackup
  discValueIterFrom discValueIter realBellmanQ compactRealBellmanBackup
  compactRealValueIter discRealBellmanBackup discRealValueIter)

/-! ### Unfolding Lemmas and Probability Kernel Properties -/

section KernelAPI

variable {n m p : ℕ}

/-- Unfolding characterization of `IsDiscreteAction`. -/
theorem isDiscreteAction_def (M : FactoredHMDP n m p) (k : Fin p) :
    M.IsDiscreteAction k ↔ M.paramDim k = 0 := Iff.rfl

/-- Simp characterization of `IsDiscreteAction`. -/
@[simp, grind =]
theorem isDiscreteAction_iff (M : FactoredHMDP n m p) (k : Fin p) :
    M.IsDiscreteAction k ↔ M.paramDim k = 0 := Iff.rfl

/-- Unfolding characterization of `IsStochasticHMDP`. -/
theorem isStochasticHMDP_def (M : FactoredHMDP n m p) :
    M.IsStochasticHMDP ↔ 0 ≤ M.discount ∧ M.discount ≤ 1 ∧
      ∀ (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim),
        0 ≤ M.boolCPF i s u ∧ M.boolCPF i s u ≤ 1 := Iff.rfl

/-- Simp characterization of `IsStochasticHMDP`. -/
@[simp, grind =]
theorem isStochasticHMDP_iff (M : FactoredHMDP n m p) :
    M.IsStochasticHMDP ↔ 0 ≤ M.discount ∧ M.discount ≤ 1 ∧
      ∀ (i : Fin n) (s : HybridState n m) (u : ActionChoice p M.paramDim),
        0 ≤ M.boolCPF i s u ∧ M.boolCPF i s u ≤ 1 := Iff.rfl

/-- Unfolding definition of `jointBoolProb`. -/
theorem jointBoolProb_def (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) (b' : Fin n → Bool) :
    M.jointBoolProb s u b' =
      ∏ i : Fin n, if b' i then M.boolCPF i s u else 1 - M.boolCPF i s u := rfl

/-- When `n = 0`, the joint boolean transition probability is identically `1`. -/
@[simp, grind =]
theorem jointBoolProb_zero (M : FactoredHMDP 0 m p) (s : HybridState 0 m)
    (u : ActionChoice p M.paramDim) (b' : Fin 0 → Bool) :
    M.jointBoolProb s u b' = 1 := by simp [jointBoolProb_def]

/-- When `n = 1`, `jointBoolProb` reduces to the single coordinate Bernoulli factor. -/
theorem jointBoolProb_one (M : FactoredHMDP 1 m p) (s : HybridState 1 m)
    (u : ActionChoice p M.paramDim) (b' : Fin 1 → Bool) :
    M.jointBoolProb s u b' = if b' 0 then M.boolCPF 0 s u else 1 - M.boolCPF 0 s u := by
  simp [jointBoolProb_def]

/-- For a stochastic HMDP, every joint boolean transition probability is nonnegative. -/
theorem jointBoolProb_nonneg {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (s : HybridState n m) (u : ActionChoice p M.paramDim) (b' : Fin n → Bool) :
    0 ≤ M.jointBoolProb s u b' := by
  rw [jointBoolProb_def]; refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs; · exact hM.boolCPF_nonneg i s u
  · exact hM.one_sub_boolCPF_nonneg i s u

/-- For a stochastic HMDP, every joint boolean transition probability is at most `1`. -/
theorem jointBoolProb_le_one {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (s : HybridState n m) (u : ActionChoice p M.paramDim) (b' : Fin n → Bool) :
    M.jointBoolProb s u b' ≤ 1 := by
  rw [jointBoolProb_def]; refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · split_ifs; · exact hM.boolCPF_nonneg i s u
    · exact hM.one_sub_boolCPF_nonneg i s u
  · split_ifs; · exact hM.boolCPF_le_one i s u
    · exact hM.one_sub_boolCPF_le_one i s u

/-- Algebraic normalization identity: the factored boolean probabilities sum to `1`. -/
@[simp]
theorem sum_jointBoolProb_eq_one (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) :
    ∑ b' : Fin n → Bool, M.jointBoolProb s u b' = 1 := by
  simp only [jointBoolProb_def]
  rw [← Fintype.prod_sum (fun (i : Fin n) (bit : Bool) ↦
    if bit then M.boolCPF i s u else 1 - M.boolCPF i s u)]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- Unfolding definition of `contTransMeasure`. -/
theorem contTransMeasure_def (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) :
    M.contTransMeasure s b' u = MeasureTheory.Measure.dirac (M.contTrans s b' u) := rfl

/-- Bochner integration against `contTransMeasure` substitutes `M.contTrans s b' u`. -/
@[simp]
theorem integral_contTransMeasure (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) (f : (Fin m → ℝ) → ℝ) :
    ∫ x', f x' ∂(M.contTransMeasure s b' u) = f (M.contTrans s b' u) :=
  MeasureTheory.integral_dirac f (M.contTrans s b' u)

/-- Unfolding definition of `coordTransMeasure`. -/
theorem coordTransMeasure_def (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) (j : Fin m) :
    M.coordTransMeasure s b' u j = MeasureTheory.Measure.dirac (M.contTrans s b' u j) := rfl

/-- Bochner integration against `coordTransMeasure` substitutes `M.contTrans s b' u j`. -/
@[simp]
theorem integral_coordTransMeasure (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) (j : Fin m) (f : ℝ → ℝ) :
    ∫ x', f x' ∂(M.coordTransMeasure s b' u j) = f (M.contTrans s b' u j) :=
  MeasureTheory.integral_dirac f (M.contTrans s b' u j)

/-- Total mass of `contTransMeasure` equals `1`. -/
@[simp]
theorem contTransMeasure_univ (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) :
    M.contTransMeasure s b' u Set.univ = 1 := by simp [contTransMeasure_def]

/-- Total mass of `coordTransMeasure` equals `1`. -/
@[simp]
theorem coordTransMeasure_univ (M : FactoredHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (u : ActionChoice p M.paramDim) (j : Fin m) :
    M.coordTransMeasure s b' u j Set.univ = 1 := by simp [coordTransMeasure_def]

end KernelAPI

/-! ### Bellman Quality, Backup, Integral Bridge, and Value Iteration Properties -/

section BellmanTheory

variable {n m p : ℕ}

/-- Unfolding definition of `bellmanQ`. -/
theorem bellmanQ_def (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) :
    M.bellmanQ V k s y =
      ∑ b' : Fin n → Bool, (M.jointBoolProb s ⟨k, y⟩ b' : EReal) *
        (M.reward s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
          (M.discount : EReal) * V (b', M.contTrans s b' ⟨k, y⟩)) := rfl

/-- Simplification of `bellmanQ` when there are zero boolean state variables (`n = 0`). -/
theorem bellmanQ_zero_bool (M : FactoredHMDP 0 m p) (V : HybridState 0 m → EReal)
    (k : Fin p) (s : HybridState 0 m) (y : Fin (M.paramDim k) → ℝ) :
    M.bellmanQ V k s y =
      M.reward s (Fin.elim0, M.contTrans s Fin.elim0 ⟨k, y⟩) ⟨k, y⟩ +
        (M.discount : EReal) * V (Fin.elim0, M.contTrans s Fin.elim0 ⟨k, y⟩) := by
  rw [bellmanQ_def, Fintype.sum_subsingleton _ Fin.elim0,
    jointBoolProb_zero, EReal.coe_one, one_mul]

/-- Explicit two-branch Bernoulli expansion of `bellmanQ` when `n = 1`. -/
theorem bellmanQ_one_bool (M : FactoredHMDP 1 m p) (V : HybridState 1 m → EReal)
    (k : Fin p) (s : HybridState 1 m) (y : Fin (M.paramDim k) → ℝ) :
    M.bellmanQ V k s y =
      (M.boolCPF 0 s ⟨k, y⟩ : EReal) *
        (M.reward s ((fun _ ↦ true), M.contTrans s (fun _ ↦ true) ⟨k, y⟩) ⟨k, y⟩ +
          (M.discount : EReal) * V ((fun _ ↦ true), M.contTrans s (fun _ ↦ true) ⟨k, y⟩)) +
      ((1 - M.boolCPF 0 s ⟨k, y⟩ : ℝ) : EReal) *
        (M.reward s ((fun _ ↦ false), M.contTrans s (fun _ ↦ false) ⟨k, y⟩) ⟨k, y⟩ +
          (M.discount : EReal) * V ((fun _ ↦ false), M.contTrans s (fun _ ↦ false) ⟨k, y⟩)) := by
  rw [bellmanQ_def, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  have htrue : ((Equiv.funUnique (Fin 1) Bool).symm true) = (fun _ ↦ true) := rfl
  have hfalse : ((Equiv.funUnique (Fin 1) Bool).symm false) = (fun _ ↦ false) := rfl
  rw [htrue, hfalse, jointBoolProb_one, jointBoolProb_one]; simp

/-- Integral-sum representation of `bellmanQ` when immediate rewards and continuation values are
coerced real-valued functions. -/
theorem bellmanQ_coe_eq_sum_integral (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (k : Fin p) (s : HybridState n m)
    (y : Fin (M.paramDim k) → ℝ)
    (r : HybridState n m → HybridState n m → ℝ) (v : HybridState n m → ℝ)
    (hr : ∀ s', M.reward s s' ⟨k, y⟩ = (r s s' : EReal))
    (hv : ∀ s', V s' = (v s' : EReal)) :
    M.bellmanQ V k s y =
      ((∑ b' : Fin n → Bool, M.jointBoolProb s ⟨k, y⟩ b' *
          ∫ x', (r s (b', x') + M.discount * v (b', x'))
            ∂(M.contTransMeasure s b' ⟨k, y⟩) : ℝ) : EReal) := by
  rw [bellmanQ_def, EReal.coe_finsetSum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [integral_contTransMeasure, hr, hv]; norm_cast

/-- Monotonicity of `bellmanQ` in the continuation value function under `IsStochasticHMDP`. -/
theorem bellmanQ_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    {V₁ V₂ : HybridState n m → EReal} (hV : V₁ ≤ V₂)
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) :
    M.bellmanQ V₁ k s y ≤ M.bellmanQ V₂ k s y := by
  rw [bellmanQ_def, bellmanQ_def]; refine Finset.sum_le_sum fun b' _ ↦ ?_
  have hp : (0 : EReal) ≤ (M.jointBoolProb s ⟨k, y⟩ b' : EReal) :=
    EReal.coe_nonneg.mpr (jointBoolProb_nonneg hM s ⟨k, y⟩ b')
  have hγ : (0 : EReal) ≤ (M.discount : EReal) := EReal.coe_nonneg.mpr hM.discount_nonneg
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV _) hγ)) hp

/-- Unfolding definition of `bellmanBackup`. -/
theorem bellmanBackup_def (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.bellmanBackup V s = ⨆ k : Fin p, ⨆ y : Fin (M.paramDim k) → ℝ, M.bellmanQ V k s y := rfl

/-- Every state-action quality value `bellmanQ V k s y` is bounded above by `bellmanBackup V s`. -/
theorem le_bellmanBackup (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) :
    M.bellmanQ V k s y ≤ M.bellmanBackup V s := by
  rw [bellmanBackup_def]; exact le_iSup_of_le k (le_iSup (M.bellmanQ V k s) y)

/-- Universal upper-bound characterization of `bellmanBackup`. -/
@[simp]
theorem bellmanBackup_le_iff (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (s : HybridState n m) (c : EReal) :
    M.bellmanBackup V s ≤ c ↔
      ∀ (k : Fin p) (y : Fin (M.paramDim k) → ℝ), M.bellmanQ V k s y ≤ c := by
  simp [bellmanBackup_def, iSup_le_iff]

/-- Order monotonicity of `bellmanBackup` for stochastic HMDPs. -/
theorem bellmanBackup_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    {V₁ V₂ : HybridState n m → EReal} (hV : V₁ ≤ V₂) :
    M.bellmanBackup V₁ ≤ M.bellmanBackup V₂ := fun s ↦ by
  rw [bellmanBackup_le_iff]
  exact fun k y ↦ (bellmanQ_mono hM hV k s y).trans (le_bellmanBackup M V₂ k s y)

/-- For a discrete action `k`, maximizing over continuous parameters evaluates `bellmanQ` at
`hk.defaultParam`. -/
theorem bellmanBackup_discreteAction (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (k : Fin p) (s : HybridState n m) (hk : M.IsDiscreteAction k) :
    (⨆ y : Fin (M.paramDim k) → ℝ, M.bellmanQ V k s y) = M.bellmanQ V k s hk.defaultParam := by
  refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup (M.bellmanQ V k s) hk.defaultParam)
  rw [hk.eq_defaultParam y]

/-- Variant of `bellmanBackup_discreteAction` accepting any witness `y₀`. -/
theorem bellmanBackup_discreteAction_eq (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (k : Fin p) (s : HybridState n m)
    (hk : M.IsDiscreteAction k) (y₀ : Fin (M.paramDim k) → ℝ) :
    (⨆ y : Fin (M.paramDim k) → ℝ, M.bellmanQ V k s y) = M.bellmanQ V k s y₀ := by
  rw [bellmanBackup_discreteAction M V k s hk, hk.eq_defaultParam y₀]

/-- When `M.IsDiscreteAction k`, maximizing over parameters evaluates `bellmanQ` at casted
`Fin.elim0`. -/
theorem bellmanBackup_discreteAction_elim0 (M : FactoredHMDP n m p)
    (V : HybridState n m → EReal) (k : Fin p) (s : HybridState n m) (hk : M.IsDiscreteAction k) :
    (⨆ y : Fin (M.paramDim k) → ℝ, M.bellmanQ V k s y) =
      M.bellmanQ V k s (fun i ↦ Fin.elim0 (Fin.cast hk i)) :=
  bellmanBackup_discreteAction M V k s hk

/-- Zero-step unfolding of `valueIterFrom`. -/
@[simp, grind =]
theorem valueIterFrom_zero (M : FactoredHMDP n m p) (V₀ : HybridState n m → EReal) :
    M.valueIterFrom V₀ 0 = V₀ := rfl

/-- Successor-step unfolding of `valueIterFrom`. -/
@[simp, grind =]
theorem valueIterFrom_succ (M : FactoredHMDP n m p) (V₀ : HybridState n m → EReal) (h : ℕ) :
    M.valueIterFrom V₀ (h + 1) = M.bellmanBackup (M.valueIterFrom V₀ h) := rfl

/-- Monotonicity of `valueIterFrom` with respect to the terminal value function `V₀`. -/
theorem valueIterFrom_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    {V₁ V₂ : HybridState n m → EReal} (hV : V₁ ≤ V₂) (h : ℕ) :
    M.valueIterFrom V₁ h ≤ M.valueIterFrom V₂ h := by
  induction h with
  | zero => exact hV
  | succ _ ih => exact bellmanBackup_mono hM ih

/-- Unfolding definition of `valueIter` in terms of `valueIterFrom 0`. -/
theorem valueIter_def (M : FactoredHMDP n m p) : M.valueIter = M.valueIterFrom 0 := rfl

/-- At horizon `0`, `valueIter` evaluates to `0` at every hybrid state. -/
@[simp, grind =]
theorem valueIter_zero (M : FactoredHMDP n m p) (s : HybridState n m) :
    M.valueIter 0 s = 0 := rfl

/-- Function-level zero-horizon identity for `valueIter`. -/
theorem valueIter_zero_eq (M : FactoredHMDP n m p) : M.valueIter 0 = 0 := rfl

/-- Successor-step Bellman recursion for `valueIter`. -/
@[simp, grind =]
theorem valueIter_succ (M : FactoredHMDP n m p) (h : ℕ) :
    M.valueIter (h + 1) = M.bellmanBackup (M.valueIter h) := rfl

/-- If `valueIterFrom` stabilizes at stage `h`, then `valueIterFrom V₀ h` is a Bellman fixed point
and every subsequent horizon `t ≥ h` equals `valueIterFrom V₀ h`. -/
theorem valueIterFrom_eq_of_succ_eq (M : FactoredHMDP n m p)
    (V₀ : HybridState n m → EReal) {h : ℕ}
    (heq : M.valueIterFrom V₀ (h + 1) = M.valueIterFrom V₀ h) :
    M.bellmanBackup (M.valueIterFrom V₀ h) = M.valueIterFrom V₀ h ∧
      ∀ t ≥ h, M.valueIterFrom V₀ t = M.valueIterFrom V₀ h := by
  have hfp : M.bellmanBackup (M.valueIterFrom V₀ h) = M.valueIterFrom V₀ h := by
    simpa [valueIterFrom_succ] using heq
  refine ⟨hfp, fun t ht ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ, valueIterFrom_succ, ih (Nat.le_add_right h d), hfp]

/-- Early-convergence stationarity for `valueIter`: once `V^{h+1} = V^h`, `V^h` is a fixed point
of `bellmanBackup` and `V^t = V^h` for all `t ≥ h`. -/
theorem valueIter_eq_of_succ_eq (M : FactoredHMDP n m p) {h : ℕ}
    (heq : M.valueIter (h + 1) = M.valueIter h) :
    M.bellmanBackup (M.valueIter h) = M.valueIter h ∧
      ∀ t ≥ h, M.valueIter t = M.valueIter h :=
  valueIterFrom_eq_of_succ_eq M 0 heq

end BellmanTheory

/-! ### Finite-Horizon Policy Evaluation and Bellman Optimality -/

section PolicyOptimality

variable {n m p : ℕ}

/-- Unfolding identity for `StagePolicy`. -/
theorem stagePolicy_def (M : FactoredHMDP n m p) :
    M.StagePolicy = (HybridState n m → ActionChoice p M.paramDim) := rfl

/-- Unfolding definition of `policyStepEval`. -/
theorem policyStepEval_def (M : FactoredHMDP n m p) (π : M.StagePolicy)
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.policyStepEval π V s = M.bellmanQ V (π s).1 s (π s).2 := rfl

/-- Any single-stage policy evaluation is bounded above by `bellmanBackup`. -/
theorem policyStepEval_le_bellmanBackup (M : FactoredHMDP n m p) (π : M.StagePolicy)
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.policyStepEval π V s ≤ M.bellmanBackup V s :=
  le_bellmanBackup M V (π s).1 s (π s).2

/-- Monotonicity of `policyStepEval` in the continuation value function under `IsStochasticHMDP`. -/
theorem policyStepEval_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (π : M.StagePolicy) {V₁ V₂ : HybridState n m → EReal} (hV : V₁ ≤ V₂) :
    M.policyStepEval π V₁ ≤ M.policyStepEval π V₂ := fun s ↦
  bellmanQ_mono hM hV (π s).1 s (π s).2

/-- Zero-horizon unfolding of `policyReturnFrom`. -/
@[simp, grind =]
theorem policyReturnFrom_zero (M : FactoredHMDP n m p) (V₀ : HybridState n m → EReal)
    (polSeq : Fin 0 → M.StagePolicy) : M.policyReturnFrom V₀ 0 polSeq = V₀ := rfl

/-- Successor-horizon unfolding of `policyReturnFrom`. -/
@[simp, grind =]
theorem policyReturnFrom_succ (M : FactoredHMDP n m p) (V₀ : HybridState n m → EReal)
    (H : ℕ) (polSeq : Fin (H + 1) → M.StagePolicy) :
    M.policyReturnFrom V₀ (H + 1) polSeq =
      M.policyStepEval (polSeq 0) (M.policyReturnFrom V₀ H (fun i ↦ polSeq i.succ)) := rfl

/-- Unfolding definition of `policyReturn` in terms of `policyReturnFrom 0`. -/
theorem policyReturn_def (M : FactoredHMDP n m p) (H : ℕ) (polSeq : Fin H → M.StagePolicy) :
    M.policyReturn H polSeq = M.policyReturnFrom 0 H polSeq := rfl

/-- At horizon `0`, `policyReturn` evaluates to `0` at every hybrid state. -/
@[simp, grind =]
theorem policyReturn_zero (M : FactoredHMDP n m p) (polSeq : Fin 0 → M.StagePolicy)
    (s : HybridState n m) : M.policyReturn 0 polSeq s = 0 := rfl

/-- Successor-horizon recursion for `policyReturn`. -/
@[simp, grind =]
theorem policyReturn_succ (M : FactoredHMDP n m p) (H : ℕ)
    (polSeq : Fin (H + 1) → M.StagePolicy) :
    M.policyReturn (H + 1) polSeq =
      M.policyStepEval (polSeq 0) (M.policyReturn H (fun i ↦ polSeq i.succ)) := rfl

/-- Unfolding characterization of `IsStageGreedy`. -/
theorem isStageGreedy_def (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (π : M.StagePolicy) :
    M.IsStageGreedy V π ↔ ∀ s, M.policyStepEval π V s = M.bellmanBackup V s := Iff.rfl

/-- Simp characterization of `IsStageGreedy`. -/
@[simp, grind =]
theorem isStageGreedy_iff (M : FactoredHMDP n m p) (V : HybridState n m → EReal)
    (π : M.StagePolicy) :
    M.IsStageGreedy V π ↔ ∀ s, M.policyStepEval π V s = M.bellmanBackup V s := Iff.rfl

/-- Bellman upper-bound theorem: for any stochastic HMDP and any `H`-stage policy `polSeq`,
`policyReturnFrom V₀ H polSeq` never exceeds `valueIterFrom V₀ H`. -/
theorem policyReturnFrom_le_valueIterFrom {M : FactoredHMDP n m p}
    (hM : M.IsStochasticHMDP) (V₀ : HybridState n m → EReal)
    (H : ℕ) (polSeq : Fin H → M.StagePolicy) (s : HybridState n m) :
    M.policyReturnFrom V₀ H polSeq s ≤ M.valueIterFrom V₀ H s := by
  induction H generalizing s with
  | zero => exact le_rfl
  | succ H ih =>
    simp only [policyReturnFrom_succ, valueIterFrom_succ]
    exact (policyStepEval_mono hM (polSeq 0) (fun s' ↦ ih (fun i ↦ polSeq i.succ) s') s).trans
      (policyStepEval_le_bellmanBackup M (polSeq 0) (M.valueIterFrom V₀ H) s)

/-- Bellman upper-bound theorem for zero terminal value: every `H`-stage policy has expected
discounted return at most `M.valueIter H s`. -/
theorem policyReturn_le_valueIter {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (H : ℕ) (polSeq : Fin H → M.StagePolicy) (s : HybridState n m) :
    M.policyReturn H polSeq s ≤ M.valueIter H s :=
  policyReturnFrom_le_valueIterFrom hM 0 H polSeq s

/-- Exact attainment of finite-horizon value iteration by a stagewise greedy policy tuple. -/
theorem policyReturnFrom_eq_valueIterFrom_of_isStageGreedy (M : FactoredHMDP n m p)
    (V₀ : HybridState n m → EReal) (H : ℕ) (polSeq : Fin H → M.StagePolicy)
    (hPol : ∀ j : Fin H, M.IsStageGreedy (M.valueIterFrom V₀ (H - 1 - j.1)) (polSeq j))
    (s : HybridState n m) :
    M.policyReturnFrom V₀ H polSeq s = M.valueIterFrom V₀ H s := by
  induction H generalizing s with
  | zero => rfl
  | succ H ih =>
    simp only [policyReturnFrom_succ, valueIterFrom_succ]
    have htail : M.policyReturnFrom V₀ H (fun i ↦ polSeq i.succ) = M.valueIterFrom V₀ H := by
      ext s'; refine ih (fun i ↦ polSeq i.succ) (fun i ↦ ?_) s'
      have hi := hPol i.succ
      have hidx : H + 1 - 1 - (i.succ).1 = H - 1 - i.1 := by rw [Fin.val_succ]; omega
      rwa [hidx] at hi
    rw [htail]
    have h0 := hPol 0
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, isStageGreedy_iff] at h0
    exact h0 s

/-- Exact attainment of `M.valueIter H` by an `H`-stage stagewise greedy policy tuple. -/
theorem policyReturn_eq_valueIter_of_isStageGreedy (M : FactoredHMDP n m p)
    (H : ℕ) (polSeq : Fin H → M.StagePolicy)
    (hPol : ∀ j : Fin H, M.IsStageGreedy (M.valueIter (H - 1 - j.1)) (polSeq j))
    (s : HybridState n m) :
    M.policyReturn H polSeq s = M.valueIter H s :=
  policyReturnFrom_eq_valueIterFrom_of_isStageGreedy M 0 H polSeq hPol s

/-- Bellman optimality of stagewise greedy policies over all competing `H`-stage policies. -/
theorem policyReturn_le_of_isStageGreedy {M : FactoredHMDP n m p}
    (hM : M.IsStochasticHMDP) (H : ℕ) (polSeq polSeq' : Fin H → M.StagePolicy)
    (hPol : ∀ j : Fin H, M.IsStageGreedy (M.valueIter (H - 1 - j.1)) (polSeq j))
    (s : HybridState n m) :
    M.policyReturn H polSeq' s ≤ M.policyReturn H polSeq s := by
  rw [policyReturn_eq_valueIter_of_isStageGreedy M H polSeq hPol s]
  exact policyReturn_le_valueIter hM H polSeq' s

end PolicyOptimality

/-! ### Discrete-vs-Continuous Action Space Comparison and Error Accumulation -/

section DiscretizationTheory

variable {n m p : ℕ}

/-- Unfolding definition of `discBellmanBackup`. -/
theorem discBellmanBackup_def (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.discBellmanBackup S V s = ⨆ k : Fin p, ⨆ y ∈ S k, M.bellmanQ V k s y := rfl

/-- Every slice member `y ∈ S k` is bounded above by `discBellmanBackup S V s`. -/
theorem le_discBellmanBackup (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V : HybridState n m → EReal) {k : Fin p} {y : Fin (M.paramDim k) → ℝ}
    (hy : y ∈ S k) (s : HybridState n m) :
    M.bellmanQ V k s y ≤ M.discBellmanBackup S V s := by
  rw [discBellmanBackup_def]; exact le_iSup_of_le k (le_biSup (M.bellmanQ V k s) hy)

/-- Universal upper-bound characterization of `discBellmanBackup`. -/
@[simp]
theorem discBellmanBackup_le_iff (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V : HybridState n m → EReal) (s : HybridState n m) (c : EReal) :
    M.discBellmanBackup S V s ≤ c ↔ ∀ (k : Fin p), ∀ y ∈ S k, M.bellmanQ V k s y ≤ c := by
  simp [discBellmanBackup_def, iSup_le_iff]

/-- Monotonicity of `discBellmanBackup` in the continuation value function for stochastic HMDPs. -/
theorem discBellmanBackup_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    {V₁ V₂ : HybridState n m → EReal} (hV : V₁ ≤ V₂) :
    M.discBellmanBackup S V₁ ≤ M.discBellmanBackup S V₂ := fun s ↦ by
  rw [discBellmanBackup_le_iff]
  exact fun k y hy ↦ (bellmanQ_mono hM hV k s y).trans (le_discBellmanBackup M S V₂ hy s)

/-- Zero-horizon unfolding of `discValueIterFrom`. -/
@[simp, grind =]
theorem discValueIterFrom_zero (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (V₀ : HybridState n m → EReal) :
    M.discValueIterFrom S V₀ 0 = V₀ := rfl

/-- Successor-horizon unfolding of `discValueIterFrom`. -/
@[simp, grind =]
theorem discValueIterFrom_succ (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (V₀ : HybridState n m → EReal) (h : ℕ) :
    M.discValueIterFrom S V₀ (h + 1) = M.discBellmanBackup S (M.discValueIterFrom S V₀ h) := rfl

/-- Unfolding definition of `discValueIter` in terms of `discValueIterFrom S 0`. -/
theorem discValueIter_def (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) :
    M.discValueIter S = M.discValueIterFrom S 0 := rfl

/-- At horizon `0`, `discValueIter` evaluates to `0` at every hybrid state. -/
@[simp, grind =]
theorem discValueIter_zero (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (s : HybridState n m) :
    M.discValueIter S 0 s = 0 := rfl

/-- Successor-horizon Bellman recursion for `discValueIter`. -/
@[simp, grind =]
theorem discValueIter_succ (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (h : ℕ) :
    M.discValueIter S (h + 1) = M.discBellmanBackup S (M.discValueIter S h) := rfl

/-- One-step discretized Bellman backup never exceeds the continuous-action Bellman backup. -/
theorem discBellmanBackup_le_bellmanBackup (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.discBellmanBackup S V s ≤ M.bellmanBackup V s := by
  rw [discBellmanBackup_le_iff]; exact fun k y _ ↦ le_bellmanBackup M V k s y

/-- Finite-horizon discretized value iteration from `V₀` never exceeds `valueIterFrom V₀`. -/
theorem discValueIterFrom_le_valueIterFrom {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (V₀ : HybridState n m → EReal) (h : ℕ) (s : HybridState n m) :
    M.discValueIterFrom S V₀ h s ≤ M.valueIterFrom V₀ h s := by
  induction h generalizing s with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [discValueIterFrom_succ, valueIterFrom_succ]
    exact (discBellmanBackup_mono hM S ih s).trans
      (discBellmanBackup_le_bellmanBackup M S (M.valueIterFrom V₀ h) s)

/-- Action-space discretization upper bound: `discValueIter` never exceeds `valueIter`. -/
theorem discValueIter_le_valueIter {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (h : ℕ) (s : HybridState n m) :
    M.discValueIter S h s ≤ M.valueIter h s :=
  discValueIterFrom_le_valueIterFrom hM S 0 h s

/-- Refining each action slice `S₁ k ⊆ S₂ k` monotonically improves `discBellmanBackup`. -/
theorem discBellmanBackup_mono_slices (M : FactoredHMDP n m p)
    {S₁ S₂ : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)}
    (hS : ∀ k, S₁ k ⊆ S₂ k) (V : HybridState n m → EReal) (s : HybridState n m) :
    M.discBellmanBackup S₁ V s ≤ M.discBellmanBackup S₂ V s := by
  rw [discBellmanBackup_le_iff]; exact fun k y hy ↦ le_discBellmanBackup M S₂ V (hS k hy) s

/-- Refining finite action slices `S₁ k ⊆ S₂ k` monotonically improves `discValueIterFrom`. -/
theorem discValueIterFrom_mono_slices {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    {S₁ S₂ : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)}
    (hS : ∀ k, S₁ k ⊆ S₂ k) (V₀ : HybridState n m → EReal) (h : ℕ) (s : HybridState n m) :
    M.discValueIterFrom S₁ V₀ h s ≤ M.discValueIterFrom S₂ V₀ h s := by
  induction h generalizing s with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [discValueIterFrom_succ]
    exact (discBellmanBackup_mono hM S₁ ih s).trans
      (discBellmanBackup_mono_slices M hS (M.discValueIterFrom S₂ V₀ h) s)

/-- Monotone improvement under finer action discretizations `S₁ k ⊆ S₂ k`. -/
theorem discValueIter_mono_slices {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    {S₁ S₂ : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)}
    (hS : ∀ k, S₁ k ⊆ S₂ k) (h : ℕ) (s : HybridState n m) :
    M.discValueIter S₁ h s ≤ M.discValueIter S₂ h s :=
  discValueIterFrom_mono_slices hM hS 0 h s

/-- When every action is purely discrete and each `S k` is nonempty, `discBellmanBackup` equals
`bellmanBackup`. -/
theorem discBellmanBackup_eq_bellmanBackup_of_discreteActions (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (hd : ∀ k, M.IsDiscreteAction k) (hne : ∀ k, (S k).Nonempty)
    (V : HybridState n m → EReal) (s : HybridState n m) :
    M.discBellmanBackup S V s = M.bellmanBackup V s := by
  refine le_antisymm (discBellmanBackup_le_bellmanBackup M S V s) ?_
  rw [bellmanBackup_le_iff]; intro k y
  obtain ⟨y₀, hy₀⟩ := hne k
  have hy : y = y₀ := ((hd k).eq_defaultParam y).trans ((hd k).eq_defaultParam y₀).symm
  exact hy ▸ le_discBellmanBackup M S V hy₀ s

/-- When every action is purely discrete and each `S k` is nonempty, `discValueIter` equals
`valueIter` at every horizon. -/
theorem discValueIter_eq_valueIter_of_discreteActions (M : FactoredHMDP n m p)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (hd : ∀ k, M.IsDiscreteAction k) (hne : ∀ k, (S k).Nonempty)
    (h : ℕ) (s : HybridState n m) :
    M.discValueIter S h s = M.valueIter h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih =>
    simp only [discValueIter_succ, valueIter_succ, funext ih]
    exact discBellmanBackup_eq_bellmanBackup_of_discreteActions M S hd hne (M.valueIter h) s

/-! ### Real-Valued Compact-Action Discretization Error Bound -/

/-- Unfolding definition of `realBellmanQ`. -/
theorem realBellmanQ_def (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (V : HybridState n m → ℝ) (k : Fin p) (s : HybridState n m)
    (y : Fin (M.paramDim k) → ℝ) :
    M.realBellmanQ r V k s y =
      ∑ b' : Fin n → Bool, M.jointBoolProb s ⟨k, y⟩ b' *
        (r s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
          M.discount * V (b', M.contTrans s b' ⟨k, y⟩)) := rfl

/-- Coercing `realBellmanQ` into `EReal` agrees with `bellmanQ` when `M.reward` coerces `r`. -/
theorem coe_realBellmanQ (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (V : HybridState n m → ℝ) (k : Fin p) (s : HybridState n m)
    (y : Fin (M.paramDim k) → ℝ)
    (hr : ∀ s', M.reward s s' ⟨k, y⟩ = (r s s' ⟨k, y⟩ : EReal)) :
    (M.realBellmanQ r V k s y : EReal) = M.bellmanQ (fun s' ↦ (V s' : EReal)) k s y := by
  rw [realBellmanQ_def, bellmanQ_def, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_; rw [hr]; norm_cast

/-- Monotonicity of `realBellmanQ` in the continuation value function under `IsStochasticHMDP`. -/
theorem realBellmanQ_mono {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    {V₁ V₂ : HybridState n m → ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s')
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) :
    M.realBellmanQ r V₁ k s y ≤ M.realBellmanQ r V₂ k s y := by
  rw [realBellmanQ_def, realBellmanQ_def]; refine Finset.sum_le_sum fun b' _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (jointBoolProb_nonneg hM s ⟨k, y⟩ b')
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV _) hM.discount_nonneg)

/-- Discounted contraction bound on `realBellmanQ` for a uniform bound `V₁ - V₂ ≤ B`. -/
theorem realBellmanQ_sub_le {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    {V₁ V₂ : HybridState n m → ℝ} {B : ℝ} (hB : ∀ s', V₁ s' - V₂ s' ≤ B)
    (k : Fin p) (s : HybridState n m) (y : Fin (M.paramDim k) → ℝ) :
    M.realBellmanQ r V₁ k s y - M.realBellmanQ r V₂ k s y ≤ M.discount * B := by
  rw [realBellmanQ_def, realBellmanQ_def, ← Finset.sum_sub_distrib]
  calc
    ∑ b' : Fin n → Bool,
        (M.jointBoolProb s ⟨k, y⟩ b' *
            (r s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
              M.discount * V₁ (b', M.contTrans s b' ⟨k, y⟩)) -
          M.jointBoolProb s ⟨k, y⟩ b' *
            (r s (b', M.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
              M.discount * V₂ (b', M.contTrans s b' ⟨k, y⟩)))
      = ∑ b' : Fin n → Bool, M.jointBoolProb s ⟨k, y⟩ b' *
          (M.discount * (V₁ (b', M.contTrans s b' ⟨k, y⟩) - V₂ (b', M.contTrans s b' ⟨k, y⟩))) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ b' : Fin n → Bool, M.jointBoolProb s ⟨k, y⟩ b' * (M.discount * B) :=
        Finset.sum_le_sum fun b' _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hB _) hM.discount_nonneg)
          (jointBoolProb_nonneg hM s ⟨k, y⟩ b')
    _ = M.discount * B := by rw [← Finset.sum_mul, sum_jointBoolProb_eq_one, one_mul]

/-- Unfolding definition of `compactRealBellmanBackup`. -/
theorem compactRealBellmanBackup_def [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ)
    (V : HybridState n m → ℝ) (s : HybridState n m) :
    M.compactRealBellmanBackup r yLo yHi V s =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        sSup (M.realBellmanQ r V k s '' Set.Icc (yLo k) (yHi k)) := rfl

/-- Zero-horizon unfolding of `compactRealValueIter`. -/
@[simp, grind =]
theorem compactRealValueIter_zero [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ) (s : HybridState n m) :
    M.compactRealValueIter r yLo yHi 0 s = 0 := rfl

/-- Successor-horizon unfolding of `compactRealValueIter`. -/
@[simp, grind =]
theorem compactRealValueIter_succ [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ) (h : ℕ) :
    M.compactRealValueIter r yLo yHi (h + 1) =
      M.compactRealBellmanBackup r yLo yHi (M.compactRealValueIter r yLo yHi h) := rfl

/-- Unfolding definition of `discRealBellmanBackup`. -/
theorem discRealBellmanBackup_def [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (hSne : ∀ k, (S k).Nonempty)
    (V : HybridState n m → ℝ) (s : HybridState n m) :
    M.discRealBellmanBackup r S hSne V s =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        (S k).sup' (hSne k) (M.realBellmanQ r V k s) := rfl

/-- Zero-horizon unfolding of `discRealValueIter`. -/
@[simp, grind =]
theorem discRealValueIter_zero [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (hSne : ∀ k, (S k).Nonempty) (s : HybridState n m) :
    M.discRealValueIter r S hSne 0 s = 0 := rfl

/-- Successor-horizon unfolding of `discRealValueIter`. -/
@[simp, grind =]
theorem discRealValueIter_succ [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ))
    (hSne : ∀ k, (S k).Nonempty) (h : ℕ) :
    M.discRealValueIter r S hSne (h + 1) =
      M.discRealBellmanBackup r S hSne (M.discRealValueIter r S hSne h) := rfl

/-- Attainment of `compactRealBellmanBackup` on compact action boxes under continuity. -/
theorem exists_mem_Icc_eq_compactRealBellmanBackup [NeZero p] (M : FactoredHMDP n m p)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ) (hyBox : ∀ k, yLo k ≤ yHi k)
    (V : HybridState n m → ℝ) (s : HybridState n m)
    (hCont : ∀ k, ContinuousOn (M.realBellmanQ r V k s) (Set.Icc (yLo k) (yHi k))) :
    ∃ k : Fin p, ∃ y ∈ Set.Icc (yLo k) (yHi k),
      M.compactRealBellmanBackup r yLo yHi V s = M.realBellmanQ r V k s y := by
  rw [compactRealBellmanBackup_def]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k ↦
    sSup (M.realBellmanQ r V k s '' Set.Icc (yLo k) (yHi k))
  have hne : (Set.Icc (yLo k) (yHi k)).Nonempty := Set.nonempty_Icc.mpr (hyBox k)
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hCont k)
  refine ⟨k, y, hy, hk.trans (le_antisymm (csSup_le (hne.image _) ?_) ?_)⟩
  · rintro _ ⟨y', hy', rfl⟩; exact hmax hy'
  · exact le_csSup (isCompact_Icc.bddAbove_image (hCont k)) (Set.mem_image_of_mem _ hy)

private theorem geom_sum_succ_horner (γ : ℝ) (h : ℕ) :
    ∑ t ∈ Finset.range (h + 1), γ ^ t = 1 + γ * ∑ t ∈ Finset.range h, γ ^ t := by
  induction h with
  | zero => simp
  | succ d ih => nth_rw 1 [Finset.sum_range_succ]; nth_rw 2 [Finset.sum_range_succ]; rw [ih]; ring

private theorem one_sub_mul_geom_sum (γ : ℝ) (h : ℕ) :
    (1 - γ) * ∑ t ∈ Finset.range h, γ ^ t = 1 - γ ^ h := by
  induction h with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Quantitative finite-horizon discretization error bound: if finite slices `S k ⊆ Icc (yLo k)
(yHi k)` approximate `realBellmanQ` within `ε` at each stage, then `discRealValueIter` never
exceeds `compactRealValueIter` and the gap at horizon `h` is at most
`ε * ∑ t ∈ Finset.range h, M.discount ^ t`. -/
theorem compactRealValueIter_sub_discRealValueIter_bounds [NeZero p]
    {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (hSne : ∀ k, (S k).Nonempty)
    (hSsub : ∀ k, ∀ y ∈ S k, y ∈ Set.Icc (yLo k) (yHi k)) {ε : ℝ}
    (hApprox : ∀ (t : ℕ) (k : Fin p) (s : HybridState n m),
      ∀ y ∈ Set.Icc (yLo k) (yHi k), ∃ y₀ ∈ S k,
        |M.realBellmanQ r (M.compactRealValueIter r yLo yHi t) k s y -
          M.realBellmanQ r (M.compactRealValueIter r yLo yHi t) k s y₀| ≤ ε)
    (h : ℕ) (s : HybridState n m) :
    0 ≤ M.compactRealValueIter r yLo yHi h s - M.discRealValueIter r S hSne h s ∧
      M.compactRealValueIter r yLo yHi h s - M.discRealValueIter r S hSne h s ≤
        ε * ∑ t ∈ Finset.range h, M.discount ^ t := by
  induction h generalizing s with
  | zero => simp
  | succ h ih =>
    set Vc := M.compactRealValueIter r yLo yHi h
    set Vd := M.discRealValueIter r S hSne h
    set E := ε * ∑ t ∈ Finset.range h, M.discount ^ t
    have hVd_le_Vc : ∀ s', Vd s' ≤ Vc s' := fun s' ↦ sub_nonneg.mp (ih s').1
    have hVc_sub_Vd : ∀ s', Vc s' - Vd s' ≤ E := fun s' ↦ (ih s').2
    have hBdd : ∀ k : Fin p, BddAbove (M.realBellmanQ r Vc k s '' Set.Icc (yLo k) (yHi k)) := by
      intro k; refine ⟨(S k).sup' (hSne k) (M.realBellmanQ r Vc k s) + ε, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨y₀, hy₀, hdiff⟩ := hApprox h k s y hy
      linarith [(le_abs_self _).trans hdiff, Finset.le_sup' (M.realBellmanQ r Vc k s) hy₀]
    simp only [compactRealValueIter_succ, discRealValueIter_succ,
      compactRealBellmanBackup_def, discRealBellmanBackup_def]
    refine ⟨sub_nonneg.mpr ?_, ?_⟩
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
        Finset.le_sup'_of_le _ (Finset.mem_univ k)
          (Finset.sup'_le (hSne k) _ fun y₀ hy₀ ↦
            (realBellmanQ_mono hM r hVd_le_Vc k s y₀).trans
              (le_csSup (hBdd k) (Set.mem_image_of_mem _ (hSsub k y₀ hy₀))))
    · have hbound :
          (Finset.univ.sup' Finset.univ_nonempty fun k ↦
              sSup (M.realBellmanQ r Vc k s '' Set.Icc (yLo k) (yHi k))) ≤
            (Finset.univ.sup' Finset.univ_nonempty fun k ↦
              (S k).sup' (hSne k) (M.realBellmanQ r Vd k s)) + (ε + M.discount * E) := by
        refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
        obtain ⟨y_wit, hy_wit⟩ := hSne k
        refine csSup_le ⟨_, Set.mem_image_of_mem _ (hSsub k y_wit hy_wit)⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; obtain ⟨y₀, hy₀, hdiff⟩ := hApprox h k s y hy
        linarith [(le_abs_self _).trans hdiff, realBellmanQ_sub_le hM r hVc_sub_Vd k s y₀,
          Finset.le_sup' (M.realBellmanQ r Vd k s) hy₀,
          Finset.le_sup' (fun k' ↦ (S k').sup' (hSne k') (M.realBellmanQ r Vd k' s))
            (Finset.mem_univ k)]
      have hgeom : ε + M.discount * E = ε * ∑ t ∈ Finset.range (h + 1), M.discount ^ t := by
        rw [geom_sum_succ_horner]; dsimp only [E]; ring
      linarith

/-- Uniform horizon-independent discretization error bound `ε / (1 - γ)` when `M.discount < 1`. -/
theorem compactRealValueIter_sub_discRealValueIter_le_div [NeZero p]
    {M : FactoredHMDP n m p} (hM : M.IsStochasticHMDP) (hγ : M.discount < 1)
    (r : HybridState n m → HybridState n m → ActionChoice p M.paramDim → ℝ)
    (yLo yHi : ∀ k : Fin p, Fin (M.paramDim k) → ℝ)
    (S : ∀ k : Fin p, Finset (Fin (M.paramDim k) → ℝ)) (hSne : ∀ k, (S k).Nonempty)
    (hSsub : ∀ k, ∀ y ∈ S k, y ∈ Set.Icc (yLo k) (yHi k)) {ε : ℝ}
    (hApprox : ∀ (t : ℕ) (k : Fin p) (s : HybridState n m),
      ∀ y ∈ Set.Icc (yLo k) (yHi k), ∃ y₀ ∈ S k,
        |M.realBellmanQ r (M.compactRealValueIter r yLo yHi t) k s y -
          M.realBellmanQ r (M.compactRealValueIter r yLo yHi t) k s y₀| ≤ ε)
    (h : ℕ) (s : HybridState n m) :
    M.compactRealValueIter r yLo yHi h s - M.discRealValueIter r S hSne h s ≤
      ε / (1 - M.discount) := by
  have hstep := (compactRealValueIter_sub_discRealValueIter_bounds
    hM r yLo yHi S hSne hSsub hApprox h s).2
  have hε_nonneg : 0 ≤ ε := by
    obtain ⟨y_wit, hy_wit⟩ := hSne 0
    obtain ⟨_, _, hdiff⟩ := hApprox 0 0 s y_wit (hSsub 0 y_wit hy_wit)
    exact (abs_nonneg _).trans hdiff
  have hpos : 0 < 1 - M.discount := sub_pos.mpr hγ
  have hpow_nonneg : 0 ≤ M.discount ^ h := pow_nonneg hM.discount_nonneg h
  have hgeom_id := one_sub_mul_geom_sum M.discount h
  have hsum_le : ∑ t ∈ Finset.range h, M.discount ^ t ≤ 1 / (1 - M.discount) := by
    rw [le_div_iff₀ hpos, mul_comm, hgeom_id]; linarith
  exact hstep.trans ((mul_le_mul_of_nonneg_left hsum_le hε_nonneg).trans_eq
    (mul_one_div ε (1 - M.discount)))

end DiscretizationTheory

/-! ### Non-Degenerate Stochastic HMDP Sanity Witness -/

section SanityWitness

/-- Concrete stochastic hybrid MDP with `1` boolean demand state, `1` continuous state, and `1`
continuous parameterized action whose feasible interval `[-1, 1]` carries quadratic tracking reward
`1 - (y - x)^2` and infeasible actions outside `[-1, 1]` carry reward `⊥`. -/
noncomputable def benchmarkQuadraticHMDP : FactoredHMDP 1 1 1 where
  paramDim := fun _ ↦ 1
  boolCPF := fun _ s _ ↦ if s.1 0 then (7 / 10 : ℝ) else (3 / 10 : ℝ)
  contTrans := fun s b' u _ ↦
    if b' 0 then s.2 0 + u.2 ⟨0, Nat.zero_lt_one⟩ - 1 else s.2 0 + u.2 ⟨0, Nat.zero_lt_one⟩
  reward := fun s _ u ↦
    let yval := u.2 ⟨0, Nat.zero_lt_one⟩
    if -1 ≤ yval ∧ yval ≤ 1 then ((1 - (yval - s.2 0) ^ 2 : ℝ) : EReal) else ⊥
  discount := 1 / 2

/-- Unfolding definition of `benchmarkQuadraticHMDP`. -/
theorem benchmarkQuadraticHMDP_def :
    benchmarkQuadraticHMDP =
      { paramDim := fun _ ↦ 1
        boolCPF := fun _ s _ ↦ if s.1 0 then (7 / 10 : ℝ) else (3 / 10 : ℝ)
        contTrans := fun s b' u _ ↦
          if b' 0 then s.2 0 + u.2 ⟨0, Nat.zero_lt_one⟩ - 1 else s.2 0 + u.2 ⟨0, Nat.zero_lt_one⟩
        reward := fun s _ u ↦
          let yval := u.2 ⟨0, Nat.zero_lt_one⟩
          if -1 ≤ yval ∧ yval ≤ 1 then ((1 - (yval - s.2 0) ^ 2 : ℝ) : EReal) else ⊥
        discount := 1 / 2 } := rfl

/-- Action parameter dimension of `benchmarkQuadraticHMDP` is `1`. -/
@[simp, grind =]
theorem benchmarkQuadraticHMDP_paramDim (k : Fin 1) : benchmarkQuadraticHMDP.paramDim k = 1 := rfl

/-- Discount factor of `benchmarkQuadraticHMDP` is `1 / 2`. -/
@[simp, grind =]
theorem benchmarkQuadraticHMDP_discount : benchmarkQuadraticHMDP.discount = 1 / 2 := rfl

private def benchIdx (k : Fin 1) : Fin (benchmarkQuadraticHMDP.paramDim k) := ⟨0, Nat.zero_lt_one⟩

/-- Reference hybrid state `(true, 0)` for `benchmarkQuadraticHMDP`. -/
def benchmarkOriginState : HybridState 1 1 := (fun _ ↦ true, fun _ ↦ 0)

/-- Unfolding definition of `benchmarkOriginState`. -/
theorem benchmarkOriginState_def : benchmarkOriginState = (fun _ ↦ true, fun _ ↦ 0) := rfl

/-- Boolean coordinate unfolding of `benchmarkOriginState`. -/
@[simp, grind =]
theorem benchmarkOriginState_fst (i : Fin 1) : benchmarkOriginState.1 i = true := rfl

/-- Continuous coordinate unfolding of `benchmarkOriginState`. -/
@[simp, grind =]
theorem benchmarkOriginState_snd (j : Fin 1) : benchmarkOriginState.2 j = 0 := rfl

/-- Coarse two-point boundary action discretization `{-1, 1}` missing the interior optimizer `0`. -/
noncomputable def coarseBoundarySlices :
    ∀ k : Fin 1, Finset (Fin (benchmarkQuadraticHMDP.paramDim k) → ℝ) :=
  fun _ ↦ {fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ)}

/-- Unfolding definition of `coarseBoundarySlices`. -/
theorem coarseBoundarySlices_def (k : Fin 1) :
    coarseBoundarySlices k = {fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ)} := rfl

/-- Simp evaluation of `coarseBoundarySlices`. -/
@[simp, grind =]
theorem coarseBoundarySlices_apply (k : Fin 1) :
    coarseBoundarySlices k = {fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ)} := rfl

/-- Refined three-point action discretization `{-1, 0, 1}` containing the interior optimizer `0`. -/
noncomputable def refinedThreePointSlices :
    ∀ k : Fin 1, Finset (Fin (benchmarkQuadraticHMDP.paramDim k) → ℝ) :=
  fun _ ↦ {fun _ ↦ (-1 : ℝ), fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)}

/-- Unfolding definition of `refinedThreePointSlices`. -/
theorem refinedThreePointSlices_def (k : Fin 1) :
    refinedThreePointSlices k = {fun _ ↦ (-1 : ℝ), fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)} := rfl

/-- Simp evaluation of `refinedThreePointSlices`. -/
@[simp, grind =]
theorem refinedThreePointSlices_apply (k : Fin 1) :
    refinedThreePointSlices k = {fun _ ↦ (-1 : ℝ), fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)} := rfl

/-- `benchmarkQuadraticHMDP` satisfies `IsStochasticHMDP` with Bernoulli probabilities `0.7` and
`0.3` and discount factor `0.5`. -/
theorem benchmarkQuadraticHMDP_isStochasticHMDP : benchmarkQuadraticHMDP.IsStochasticHMDP := by
  rw [isStochasticHMDP_iff]
  refine ⟨by norm_num [benchmarkQuadraticHMDP], by norm_num [benchmarkQuadraticHMDP], ?_⟩
  intro i s u; fin_cases i; simp only [benchmarkQuadraticHMDP]
  split_ifs <;> constructor <;> norm_num

private theorem benchmarkQuadraticHMDP_bellmanQ_zero {V : HybridState 1 1 → EReal}
    (hV : ∀ s', V s' = 0) (k : Fin 1) (y : Fin (benchmarkQuadraticHMDP.paramDim k) → ℝ) :
    benchmarkQuadraticHMDP.bellmanQ V k benchmarkOriginState y =
      if -1 ≤ y (benchIdx k) ∧ y (benchIdx k) ≤ 1 then
        ((1 - (y (benchIdx k)) ^ 2 : ℝ) : EReal) else ⊥ := by
  rw [bellmanQ_one_bool, hV, hV]; simp only [mul_zero, add_zero]
  have hk : k = 0 := Subsingleton.elim k 0; subst hk
  change (if benchmarkOriginState.1 0 then ((7 / 10 : ℝ) : EReal) else ((3 / 10 : ℝ) : EReal)) *
      (if -1 ≤ y (benchIdx 0) ∧ y (benchIdx 0) ≤ 1 then
        ((1 - (y (benchIdx 0) - benchmarkOriginState.2 0) ^ 2 : ℝ) : EReal) else ⊥) +
    ((1 - (if benchmarkOriginState.1 0 then (7 / 10 : ℝ) else (3 / 10 : ℝ)) : ℝ) : EReal) *
      (if -1 ≤ y (benchIdx 0) ∧ y (benchIdx 0) ≤ 1 then
        ((1 - (y (benchIdx 0) - benchmarkOriginState.2 0) ^ 2 : ℝ) : EReal) else ⊥) =
    if -1 ≤ y (benchIdx 0) ∧ y (benchIdx 0) ≤ 1 then ((1 - (y (benchIdx 0)) ^ 2 : ℝ) : EReal) else ⊥
  simp only [benchmarkOriginState_fst, benchmarkOriginState_snd, ↓reduceIte, sub_zero]
  split_ifs
  · norm_cast; ring
  · rw [EReal.coe_mul_bot_of_pos (by norm_num), EReal.coe_mul_bot_of_pos (by norm_num),
      EReal.bot_add]

/-- Exact one-step continuous-action optimal value at `benchmarkOriginState` equals `1`. -/
theorem benchmarkQuadraticHMDP_valueIter_one :
    benchmarkQuadraticHMDP.valueIter 1 benchmarkOriginState = 1 := by
  rw [valueIter_succ]; refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]; intro k y
    rw [benchmarkQuadraticHMDP_bellmanQ_zero (valueIter_zero _) k y]
    split_ifs; · exact_mod_cast (sub_le_self 1 (sq_nonneg (y (benchIdx k))))
    · exact bot_le
  · let y0 : Fin (benchmarkQuadraticHMDP.paramDim 0) → ℝ := fun _ ↦ 0
    refine (le_bellmanBackup benchmarkQuadraticHMDP _ 0 benchmarkOriginState y0).trans' ?_
    rw [benchmarkQuadraticHMDP_bellmanQ_zero (valueIter_zero _) 0 y0]
    change (1 : EReal) ≤ if -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 then ((1 - (0 : ℝ) ^ 2 : ℝ) : EReal) else ⊥
    norm_num

/-- On the coarse boundary grid `{-1, 1}`, one-step discretized value iteration equals `0`. -/
theorem benchmarkQuadraticHMDP_discValueIter_coarse_one :
    benchmarkQuadraticHMDP.discValueIter coarseBoundarySlices 1 benchmarkOriginState = 0 := by
  rw [discValueIter_succ]; refine le_antisymm ?_ ?_
  · rw [discBellmanBackup_le_iff]; intro k y hy
    have hk : k = 0 := Subsingleton.elim k 0; subst hk
    rw [benchmarkQuadraticHMDP_bellmanQ_zero
      (discValueIter_zero benchmarkQuadraticHMDP coarseBoundarySlices) 0 y]
    rw [coarseBoundarySlices_def] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · change (if -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 then ((1 - (-1 : ℝ) ^ 2 : ℝ) : EReal) else ⊥) ≤ 0
      norm_num
    · change (if -1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 then ((1 - (1 : ℝ) ^ 2 : ℝ) : EReal) else ⊥) ≤ 0
      norm_num
  · let y1 : Fin (benchmarkQuadraticHMDP.paramDim 0) → ℝ := fun _ ↦ 1
    have hmem : y1 ∈ coarseBoundarySlices 0 := by
      rw [coarseBoundarySlices_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y1)
    refine (le_discBellmanBackup benchmarkQuadraticHMDP coarseBoundarySlices _
      hmem benchmarkOriginState).trans' ?_
    rw [benchmarkQuadraticHMDP_bellmanQ_zero
      (discValueIter_zero benchmarkQuadraticHMDP coarseBoundarySlices) 0 y1]
    change (0 : EReal) ≤ if -1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 then ((1 - (1 : ℝ) ^ 2 : ℝ) : EReal) else ⊥
    norm_num

/-- Strict suboptimality of coarse action discretization: `coarseBoundarySlices` misses the unique
interior optimizer `0` and achieves strictly smaller value than continuous-action value iteration,
whereas `refinedThreePointSlices` recovers the exact continuous optimum. -/
theorem benchmarkQuadraticHMDP_coarse_lt_valueIter :
    benchmarkQuadraticHMDP.discValueIter coarseBoundarySlices 1 benchmarkOriginState <
      benchmarkQuadraticHMDP.valueIter 1 benchmarkOriginState ∧
    benchmarkQuadraticHMDP.discValueIter refinedThreePointSlices 1 benchmarkOriginState =
      benchmarkQuadraticHMDP.valueIter 1 benchmarkOriginState := by
  rw [benchmarkQuadraticHMDP_discValueIter_coarse_one, benchmarkQuadraticHMDP_valueIter_one]
  refine ⟨by norm_num, le_antisymm ?_ ?_⟩
  · rw [← benchmarkQuadraticHMDP_valueIter_one]
    exact discValueIter_le_valueIter benchmarkQuadraticHMDP_isStochasticHMDP
      refinedThreePointSlices 1 benchmarkOriginState
  · rw [discValueIter_succ]
    let y0 : Fin (benchmarkQuadraticHMDP.paramDim 0) → ℝ := fun _ ↦ 0
    have hmem : y0 ∈ refinedThreePointSlices 0 := by
      rw [refinedThreePointSlices_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y0 _)
    refine (le_discBellmanBackup benchmarkQuadraticHMDP refinedThreePointSlices _
      hmem benchmarkOriginState).trans' ?_
    rw [benchmarkQuadraticHMDP_bellmanQ_zero
      (discValueIter_zero benchmarkQuadraticHMDP refinedThreePointSlices) 0 y0]
    change (1 : EReal) ≤ if -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 then ((1 - (0 : ℝ) ^ 2 : ℝ) : EReal) else ⊥
    norm_num

end SanityWitness

end Papers.arxiv_2511_02093
