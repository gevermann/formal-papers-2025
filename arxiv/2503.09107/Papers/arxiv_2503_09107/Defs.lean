module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gökçe Dayanıklı, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases

/-!
# SKIR Rumor Propagation Network and Graphon Game Definitions

This module sets up the mathematical models, dynamics, costs, equilibrium predicates, and
standing boundedness assumptions for the finite-player network SKIR rumor propagation game and
its continuum graphon game limit.

## Main declarations

- `SKIRState`: the four rumor propagation compartments (`S`, `K`, `I`, `R`) with `Fintype`,
  `Inhabited`, and canonical `Fin 4` equivalence `SKIRState.finEquiv`.
- `transitionRate`, `kolmogorovDrift`: the controlled Markov transition rate matrix and forward
  Kolmogorov-Fokker-Planck drift operator.
- `runningCost`, `terminalCost`, `IsStateDist`: individual running and terminal costs and the
  probability simplex predicate on `SKIRState`.
- `FiniteNetworkGame`, `finiteEmpiricalAggregate`, `finiteTransitionRateKtoI`,
  `finiteJointRate`, `IsFiniteJointTrajectory`, `finiteJointTrajectory`, `finiteExpectedCost`,
  `IsFinitePlayerNashEquilibrium`: the finite-player Markovian network game and exact joint
  continuous-time Markov chain formulation.
- `GraphonRumorGame`, `generalGraphonAggregate`, `graphonAggregateI`, `graphonAggregateK`,
  `IsAdmissibleControl`, `IsAdmissibleProfile`, `IsAgentStateTrajectory`,
  `agentStateTrajectory`, `agentExpectedCost`, `IsPopulationConsistent`,
  `IsGraphonNashEquilibriumWith`, `IsGraphonNashEquilibrium`: the continuum graphon game model
  over the unit interval with `TauCeti.DenseGraphLimits.Graphon`.
- `HasStandingBoundsI`, `HasStandingBoundsII`, `runningCostBound`: standing continuity,
  Lipschitz, and boundedness hypotheses together with the uniform running-cost bound.
- `benchmarkFiniteGame`, `benchmarkGraphonGame`: non-degenerate benchmark instances witnessing
  consistency of the standing assumptions.

## Source correspondence

Formalizes Section `\label{sec:model}` (`\label{subsec:model_finite}`, `\label{eq:trans_K_I}`,
Definition of $N$-player Nash equilibrium, `\label{subsec:model_graphon}`, `\label{eq:(2)}`,
Definition of graphon game Nash equilibrium), Assumption `\label{assu:fbode_nash}` in Section
`\label{sec:theory}`, and the uniform running-cost bound in `\label{app:exproofdetail}`.

## Formalization notes

In the finite-player Nash equilibrium display of Section II.A (Definition II.1), the
left-hand side writes player index `j` while the universal quantifier binds player index `i`;
matching the accompanying prose ("no player can gain from a unilateral deviation"),
`IsFinitePlayerNashEquilibrium` evaluates the equilibrium cost at the same player index `i` as
the deviated cost.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## SKIR Compartments and Transition Generator -/

/-- The four rumor-propagation states: uninformed (`S`), actively spreading truth (`K`), actively
spreading fake news/rumor (`I`), and uninterested/removed (`R`). -/
inductive SKIRState : Type
  | S
  | K
  | I
  | R
  deriving DecidableEq, Repr

namespace SKIRState

/-- Canonical bijection between `SKIRState` and `Fin 4`. -/
def finEquiv : SKIRState ≃ Fin 4 where
  toFun
    | .S => 0
    | .K => 1
    | .I => 2
    | .R => 3
  invFun
    | 0 => .S
    | 1 => .K
    | 2 => .I
    | 3 => .R
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Defining equality for `SKIRState.finEquiv`. -/
theorem finEquiv_def :
    finEquiv =
      ⟨fun | .S => 0 | .K => 1 | .I => 2 | .R => 3,
       fun | 0 => .S | 1 => .K | 2 => .I | 3 => .R,
       fun e ↦ by cases e <;> rfl,
       fun i ↦ by fin_cases i <;> rfl⟩ := rfl

instance : Fintype SKIRState := Fintype.ofEquiv (Fin 4) finEquiv.symm

instance : Inhabited SKIRState := ⟨.S⟩

/-- Exact cardinality of `SKIRState`. -/
@[simp, grind =]
theorem card_eq : Fintype.card SKIRState = 4 := by
  rw [Fintype.card_congr finEquiv, Fintype.card_fin]

/-- Expand a sum over `SKIRState` into its four compartment terms. -/
@[simp, grind =]
theorem sum_eq (f : SKIRState → ℝ) :
    ∑ e : SKIRState, f e = f .S + f .K + f .I + f .R := by
  rw [← Equiv.sum_comp finEquiv.symm f, Fin.sum_univ_four]
  simp only [finEquiv, Equiv.coe_fn_symm_mk]

end SKIRState

/-- The controlled Markov transition rate matrix entry `Q(e₁, e₂)` for an agent with base
meeting rates `βS`, `βK`, `βI`, forgetting rates `μK`, `μI`, communication rate `α`, and
weighted neighbor aggregates `zK` and `zI`. -/
def transitionRate (βS βK βI μK μI α zK zI : ℝ) (e₁ e₂ : SKIRState) : ℝ :=
  match e₁, e₂ with
  | .S, .S => -(βS * α * zK + βS * α * zI)
  | .S, .K => βS * α * zK
  | .S, .I => βS * α * zI
  | .S, .R => 0
  | .K, .S => 0
  | .K, .K => -(βK * α * zI + μK)
  | .K, .I => βK * α * zI
  | .K, .R => μK
  | .I, .S => 0
  | .I, .K => βI * α * zK
  | .I, .I => -(βI * α * zK + μI)
  | .I, .R => μI
  | .R, _ => 0

/-- Defining equality for `transitionRate`. -/
theorem transitionRate_def (βS βK βI μK μI α zK zI : ℝ) (e₁ e₂ : SKIRState) :
    transitionRate βS βK βI μK μI α zK zI e₁ e₂ =
      match e₁, e₂ with
      | .S, .S => -(βS * α * zK + βS * α * zI)
      | .S, .K => βS * α * zK
      | .S, .I => βS * α * zI
      | .S, .R => 0
      | .K, .S => 0
      | .K, .K => -(βK * α * zI + μK)
      | .K, .I => βK * α * zI
      | .K, .R => μK
      | .I, .S => 0
      | .I, .K => βI * α * zK
      | .I, .I => -(βI * α * zK + μI)
      | .I, .R => μI
      | .R, _ => 0 := rfl

section TransitionRateSimp

variable (βS βK βI μK μI α zK zI : ℝ)

/-- Transition rate from `S` to `S`. -/
@[simp, grind =]
theorem transitionRate_S_S :
    transitionRate βS βK βI μK μI α zK zI .S .S = -(βS * α * zK + βS * α * zI) := rfl

/-- Transition rate from `S` to `K`. -/
@[simp, grind =]
theorem transitionRate_S_K :
    transitionRate βS βK βI μK μI α zK zI .S .K = βS * α * zK := rfl

/-- Transition rate from `S` to `I`. -/
@[simp, grind =]
theorem transitionRate_S_I :
    transitionRate βS βK βI μK μI α zK zI .S .I = βS * α * zI := rfl

/-- Transition rate from `S` to `R`. -/
@[simp, grind =]
theorem transitionRate_S_R :
    transitionRate βS βK βI μK μI α zK zI .S .R = 0 := rfl

/-- Transition rate from `K` to `S`. -/
@[simp, grind =]
theorem transitionRate_K_S :
    transitionRate βS βK βI μK μI α zK zI .K .S = 0 := rfl

/-- Transition rate from `K` to `K`. -/
@[simp, grind =]
theorem transitionRate_K_K :
    transitionRate βS βK βI μK μI α zK zI .K .K = -(βK * α * zI + μK) := rfl

/-- Transition rate from `K` to `I`. -/
@[simp, grind =]
theorem transitionRate_K_I :
    transitionRate βS βK βI μK μI α zK zI .K .I = βK * α * zI := rfl

/-- Transition rate from `K` to `R`. -/
@[simp, grind =]
theorem transitionRate_K_R :
    transitionRate βS βK βI μK μI α zK zI .K .R = μK := rfl

/-- Transition rate from `I` to `S`. -/
@[simp, grind =]
theorem transitionRate_I_S :
    transitionRate βS βK βI μK μI α zK zI .I .S = 0 := rfl

/-- Transition rate from `I` to `K`. -/
@[simp, grind =]
theorem transitionRate_I_K :
    transitionRate βS βK βI μK μI α zK zI .I .K = βI * α * zK := rfl

/-- Transition rate from `I` to `I`. -/
@[simp, grind =]
theorem transitionRate_I_I :
    transitionRate βS βK βI μK μI α zK zI .I .I = -(βI * α * zK + μI) := rfl

/-- Transition rate from `I` to `R`. -/
@[simp, grind =]
theorem transitionRate_I_R :
    transitionRate βS βK βI μK μI α zK zI .I .R = μI := rfl

/-- Transition rate out of absorbing state `R`. -/
@[simp, grind =]
theorem transitionRate_R (e₂ : SKIRState) :
    transitionRate βS βK βI μK μI α zK zI .R e₂ = 0 := rfl

end TransitionRateSimp

/-- Every row of the transition rate matrix sums to zero. -/
theorem sum_transitionRate_eq_zero (βS βK βI μK μI α zK zI : ℝ) (e₁ : SKIRState) :
    ∑ e₂ : SKIRState, transitionRate βS βK βI μK μI α zK zI e₁ e₂ = 0 := by
  rw [SKIRState.sum_eq]
  cases e₁ <;> simp

/-- Off-diagonal entries of the transition rate matrix are nonnegative whenever all parameters,
control values, and aggregates are nonnegative. -/
theorem transitionRate_nonneg_of_ne {βS βK βI μK μI α zK zI : ℝ}
    (hβS : 0 ≤ βS) (hβK : 0 ≤ βK) (hβI : 0 ≤ βI) (hμK : 0 ≤ μK) (hμI : 0 ≤ μI)
    (hα : 0 ≤ α) (hzK : 0 ≤ zK) (hzI : 0 ≤ zI) {e₁ e₂ : SKIRState} (hne : e₁ ≠ e₂) :
    0 ≤ transitionRate βS βK βI μK μI α zK zI e₁ e₂ := by
  cases e₁ <;> cases e₂
  all_goals first
    | exact absurd rfl hne
    | exact le_rfl
    | exact hμK
    | exact hμI
    | exact mul_nonneg (mul_nonneg hβS hα) hzK
    | exact mul_nonneg (mul_nonneg hβS hα) hzI
    | exact mul_nonneg (mul_nonneg hβK hα) hzI
    | exact mul_nonneg (mul_nonneg hβI hα) hzK

/-- The forward Kolmogorov-Fokker-Planck drift `(p Q)(e) = ∑ e', p e' * Q(e', e)` evaluated at
source-state feedback controls `α e'`. -/
def kolmogorovDrift (βS βK βI μK μI : ℝ) (α : SKIRState → ℝ) (zK zI : ℝ)
    (p : SKIRState → ℝ) (e : SKIRState) : ℝ :=
  ∑ e' : SKIRState, p e' * transitionRate βS βK βI μK μI (α e') zK zI e' e

/-- Defining equality for `kolmogorovDrift`. -/
theorem kolmogorovDrift_def (βS βK βI μK μI : ℝ) (α : SKIRState → ℝ) (zK zI : ℝ)
    (p : SKIRState → ℝ) (e : SKIRState) :
    kolmogorovDrift βS βK βI μK μI α zK zI p e =
      ∑ e' : SKIRState, p e' * transitionRate βS βK βI μK μI (α e') zK zI e' e := rfl

/-- The Kolmogorov drift conserves total mass across the four states. -/
theorem sum_kolmogorovDrift_eq_zero (βS βK βI μK μI : ℝ) (α : SKIRState → ℝ) (zK zI : ℝ)
    (p : SKIRState → ℝ) :
    ∑ e : SKIRState, kolmogorovDrift βS βK βI μK μI α zK zI p e = 0 := by
  simp only [kolmogorovDrift_def]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e' _ ↦ by
    rw [← Finset.mul_sum, sum_transitionRate_eq_zero, mul_zero]

/-- On the boundary face `p e = 0` of the nonnegative orthant, `kolmogorovDrift` points inward
whenever all transition parameters, controls, and aggregates are nonnegative. -/
theorem kolmogorovDrift_nonneg_of_eq_zero {βS βK βI μK μI : ℝ}
    (hβS : 0 ≤ βS) (hβK : 0 ≤ βK) (hβI : 0 ≤ βI) (hμK : 0 ≤ μK) (hμI : 0 ≤ μI)
    {α : SKIRState → ℝ} (hα : ∀ e', 0 ≤ α e') {zK zI : ℝ} (hzK : 0 ≤ zK) (hzI : 0 ≤ zI)
    {p : SKIRState → ℝ} (hp : ∀ e', 0 ≤ p e') {e : SKIRState} (hpe : p e = 0) :
    0 ≤ kolmogorovDrift βS βK βI μK μI α zK zI p e := by
  refine Finset.sum_nonneg fun e' _ ↦ ?_
  by_cases he : e' = e
  · subst he
    rw [hpe, zero_mul]
  · exact mul_nonneg (hp e')
      (transitionRate_nonneg_of_ne hβS hβK hβI hμK hμI (hα e') hzK hzI he)

/-! ## Running Cost, Terminal Cost, and Probability Simplex -/

/-- Individual running cost `f(t, e, α)` at time `t`, compartment `e`, and communication rate
`α`, given regulator target rate `lamI` for state `I` and truth-spreading reward `lamK` for state
`K`. The aggregate argument `z` present in the paper's type signature does not enter the
formula. -/
def runningCost (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (α : ℝ) : ℝ :=
  (if e = .I then (1 / 2 : ℝ) * (lamI t - α) ^ 2 else 0) -
    (if e = .K then lamK t else 0) + (1 / 2 : ℝ) * (1 - α) ^ 2

/-- Defining equality for `runningCost`. -/
theorem runningCost_def (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (α : ℝ) :
    runningCost lamK lamI t e α =
      (if e = .I then (1 / 2 : ℝ) * (lamI t - α) ^ 2 else 0) -
        (if e = .K then lamK t else 0) + (1 / 2 : ℝ) * (1 - α) ^ 2 := rfl

/-- Running cost in state `S`. -/
@[simp, grind =]
theorem runningCost_S (lamK lamI : ℝ → ℝ) (t α : ℝ) :
    runningCost lamK lamI t .S α = (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  simp [runningCost]

/-- Running cost in state `K`. -/
@[simp, grind =]
theorem runningCost_K (lamK lamI : ℝ → ℝ) (t α : ℝ) :
    runningCost lamK lamI t .K α = -lamK t + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  simp [runningCost]

/-- Running cost in state `I`. -/
@[simp, grind =]
theorem runningCost_I (lamK lamI : ℝ → ℝ) (t α : ℝ) :
    runningCost lamK lamI t .I α =
      (1 / 2 : ℝ) * (lamI t - α) ^ 2 + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  simp [runningCost]

/-- Running cost in state `R`. -/
@[simp, grind =]
theorem runningCost_R (lamK lamI : ℝ → ℝ) (t α : ℝ) :
    runningCost lamK lamI t .R α = (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  simp [runningCost]

/-- Individual terminal cost `g(e) = c * 1_{e = I}` penalizing remaining in state `I` at `T`. -/
def terminalCost (c : ℝ) (e : SKIRState) : ℝ :=
  if e = .I then c else 0

/-- Defining equality for `terminalCost`. -/
theorem terminalCost_def (c : ℝ) (e : SKIRState) :
    terminalCost c e = if e = .I then c else 0 := rfl

/-- Terminal cost in state `S`. -/
@[simp, grind =]
theorem terminalCost_S (c : ℝ) : terminalCost c .S = 0 := rfl

/-- Terminal cost in state `K`. -/
@[simp, grind =]
theorem terminalCost_K (c : ℝ) : terminalCost c .K = 0 := rfl

/-- Terminal cost in state `I`. -/
@[simp, grind =]
theorem terminalCost_I (c : ℝ) : terminalCost c .I = c := rfl

/-- Terminal cost in state `R`. -/
@[simp, grind =]
theorem terminalCost_R (c : ℝ) : terminalCost c .R = 0 := rfl

/-- A distribution `p : SKIRState → ℝ` lies in the probability simplex over `SKIRState`. -/
def IsStateDist (p : SKIRState → ℝ) : Prop :=
  (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1

/-- Defining equality for `IsStateDist`. -/
theorem isStateDist_def (p : SKIRState → ℝ) :
    IsStateDist p = ((∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1) := rfl

/-- Coordinatewise characterization of `IsStateDist`. -/
@[simp, grind =]
theorem isStateDist_iff (p : SKIRState → ℝ) :
    IsStateDist p ↔ (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 := Iff.rfl

/-- Every state probability in `IsStateDist p` is nonnegative. -/
theorem IsStateDist.nonneg {p : SKIRState → ℝ} (hp : IsStateDist p) (e : SKIRState) :
    0 ≤ p e := hp.1 e

/-- The probabilities in `IsStateDist p` sum to `1`. -/
theorem IsStateDist.sum_eq_one {p : SKIRState → ℝ} (hp : IsStateDist p) :
    ∑ e, p e = 1 := hp.2

/-- Every state probability in `IsStateDist p` is at most `1`. -/
theorem IsStateDist.le_one {p : SKIRState → ℝ} (hp : IsStateDist p) (e : SKIRState) :
    p e ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun e' _ ↦ hp.1 e') (Finset.mem_univ e)

/-- Every state probability in `IsStateDist p` has absolute value at most `1`. -/
theorem IsStateDist.abs_le_one {p : SKIRState → ℝ} (hp : IsStateDist p) (e : SKIRState) :
    |p e| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hp.nonneg e], hp.le_one e⟩

/-! ## Finite N-Player Network Game -/

/-- The finite `N`-player SKIR rumor-propagation network game with undirected interaction
weights `w_{ij} ∈ [0, 1]`, player- and state-dependent meeting intensities `βS`, `βK`, `βI`,
forgetting rates `μK`, `μI`, regulator policy functions `lamK`, `lamI`, terminal penalties `c_j`,
and independent initial state distributions `p_0^{j,N}`. -/
@[ext]
structure FiniteNetworkGame (N : ℕ) where
  /-- Time horizon `T`. -/
  horizon : ℝ
  /-- Upper bound `Abar` on admissible communication rates. -/
  controlBound : ℝ
  /-- Symmetric adjacency weights `w_{ij} ∈ [0, 1]` on the `N`-player network. -/
  weights : Fin N → Fin N → ℝ
  /-- Symmetry of interaction weights. -/
  weights_symm : ∀ i j, weights i j = weights j i
  /-- Interaction weights lie in `[0, 1]`. -/
  weights_mem : ∀ i j, weights i j ∈ Icc (0 : ℝ) 1
  /-- Player-specific base meeting intensity in state `S`. -/
  βS : Fin N → ℝ
  /-- Player-specific base meeting intensity in state `K`. -/
  βK : Fin N → ℝ
  /-- Player-specific base meeting intensity in state `I`. -/
  βI : Fin N → ℝ
  /-- Constant forgetting rate from `K` to `R`. -/
  μK : ℝ
  /-- Constant forgetting rate from `I` to `R`. -/
  μI : ℝ
  /-- Regulator reward function for state `K`. -/
  lamK : ℝ → ℝ
  /-- Regulator target communication rate for state `I`. -/
  lamI : ℝ → ℝ
  /-- Player-specific terminal penalty `c_j` in state `I`. -/
  terminalPenalty : Fin N → ℝ
  /-- Initial state distribution `p_0^{j,N}` for each player `j`. -/
  initDist : Fin N → SKIRState → ℝ

/-- Weighted empirical aggregate `Z_{t, target}^{j, N}` of players in compartment `target` as
perceived by player `j` under pure configuration `x` and controls `α`. -/
def finiteEmpiricalAggregate (N : ℕ) (w : Fin N → Fin N → ℝ) (target : SKIRState)
    (α : Fin N → SKIRState → ℝ) (x : Fin N → SKIRState) (j : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, w i j * α i (x i) * (if x i = target then 1 else 0)

/-- Defining equality for `finiteEmpiricalAggregate`. -/
theorem finiteEmpiricalAggregate_def (N : ℕ) (w : Fin N → Fin N → ℝ) (target : SKIRState)
    (α : Fin N → SKIRState → ℝ) (x : Fin N → SKIRState) (j : Fin N) :
    finiteEmpiricalAggregate N w target α x j =
      (1 / (N : ℝ)) * ∑ i : Fin N, w i j * α i (x i) * (if x i = target then 1 else 0) := rfl

/-- When all interaction weights and communication rates equal `1`, the weighted aggregate reduces
to the unweighted compartment fraction of the standard SKIR model. -/
theorem finiteEmpiricalAggregate_const_one (N : ℕ) (target : SKIRState) (x : Fin N → SKIRState)
    (j : Fin N) :
    finiteEmpiricalAggregate N (fun _ _ ↦ 1) target (fun _ _ ↦ 1) x j =
      (1 / (N : ℝ)) * ∑ i : Fin N, (if x i = target then (1 : ℝ) else 0) := by
  simp [finiteEmpiricalAggregate]

/-- Player `j`'s transition rate from `K` to `I` in configuration `x` under controls `α`. -/
def finiteTransitionRateKtoI (N : ℕ) (G : FiniteNetworkGame N)
    (α : Fin N → SKIRState → ℝ) (x : Fin N → SKIRState) (j : Fin N) : ℝ :=
  G.βK j * α j .K * finiteEmpiricalAggregate N G.weights .I α x j

/-- Defining equality for `finiteTransitionRateKtoI`. -/
theorem finiteTransitionRateKtoI_def (N : ℕ) (G : FiniteNetworkGame N)
    (α : Fin N → SKIRState → ℝ) (x : Fin N → SKIRState) (j : Fin N) :
    finiteTransitionRateKtoI N G α x j =
      G.βK j * α j .K * finiteEmpiricalAggregate N G.weights .I α x j := rfl

/-- Off-diagonal jump rate from joint configuration `x` to configuration `x'` (`x' ≠ x`) in the
`N`-player continuous-time Markov chain under feedback profile `α` at time `t`. -/
def finiteJointOffDiagRate {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (t : ℝ) (x x' : Fin N → SKIRState) : ℝ :=
  ∑ j : Fin N,
    if x' = Function.update x j (x' j) then
      transitionRate (G.βS j) (G.βK j) (G.βI j) G.μK G.μI (α j t (x j))
        (finiteEmpiricalAggregate N G.weights .K (fun i ↦ α i t) x j)
        (finiteEmpiricalAggregate N G.weights .I (fun i ↦ α i t) x j)
        (x j) (x' j)
    else 0

/-- Generator entry `Q^N(t, x, x')` of the joint `N`-player continuous-time Markov chain on
`Fin N → SKIRState` under Markovian feedback strategy profile `α`. -/
def finiteJointRate {N : ℕ} (G : FiniteNetworkGame N) (α : Fin N → ℝ → SKIRState → ℝ)
    (t : ℝ) (x x' : Fin N → SKIRState) : ℝ :=
  if x' = x then
    -∑ y ∈ Finset.univ.erase x, finiteJointOffDiagRate G α t x y
  else
    finiteJointOffDiagRate G α t x x'

/-- Defining equality for `finiteJointRate`. -/
theorem finiteJointRate_def {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (t : ℝ) (x x' : Fin N → SKIRState) :
    finiteJointRate G α t x x' =
      if x' = x then -∑ y ∈ Finset.univ.erase x, finiteJointOffDiagRate G α t x y
      else finiteJointOffDiagRate G α t x x' := rfl

/-- Every row of the joint `N`-player CTMC generator sums to zero. -/
theorem sum_finiteJointRate_eq_zero {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (t : ℝ) (x : Fin N → SKIRState) :
    ∑ x' : Fin N → SKIRState, finiteJointRate G α t x x' = 0 := by
  have hsplit : ∑ x' : Fin N → SKIRState, finiteJointRate G α t x x' =
      finiteJointRate G α t x x +
        ∑ x' ∈ Finset.univ.erase x, finiteJointRate G α t x x' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  rw [hsplit]
  have hdiag : finiteJointRate G α t x x =
      -∑ y ∈ Finset.univ.erase x, finiteJointOffDiagRate G α t x y := by
    simp [finiteJointRate]
  have hoff : ∑ x' ∈ Finset.univ.erase x, finiteJointRate G α t x x' =
      ∑ y ∈ Finset.univ.erase x, finiteJointOffDiagRate G α t x y :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [Finset.mem_erase] at hy
      simp [finiteJointRate, hy.1]
  rw [hdiag, hoff, neg_add_cancel]

/-- Off-diagonal entries of `finiteJointRate` are nonnegative whenever all rates and controls are
nonnegative. -/
theorem finiteJointRate_nonneg_of_ne {N : ℕ} (G : FiniteNetworkGame N)
    (hβS : ∀ j, 0 ≤ G.βS j) (hβK : ∀ j, 0 ≤ G.βK j) (hβI : ∀ j, 0 ≤ G.βI j)
    (hμK : 0 ≤ G.μK) (hμI : 0 ≤ G.μI) {α : Fin N → ℝ → SKIRState → ℝ} {t : ℝ}
    (hα : ∀ j e, 0 ≤ α j t e) {x x' : Fin N → SKIRState} (hne : x ≠ x') :
    0 ≤ finiteJointRate G α t x x' := by
  have hne' : ¬(x' = x) := fun h ↦ hne h.symm
  rw [finiteJointRate, ite_eq_right hne']
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hupd : x' = Function.update x j (x' j)
  · rw [ite_eq_left hupd]
    by_cases hxj : x j = x' j
    · exfalso
      apply hne
      calc x = Function.update x j (x j) := (Function.update_eq_self j x).symm
        _ = Function.update x j (x' j) := by rw [hxj]
        _ = x' := hupd.symm
    · have hzk : 0 ≤ finiteEmpiricalAggregate N G.weights .K (fun i ↦ α i t) x j := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
        refine mul_nonneg (mul_nonneg (G.weights_mem i j).1 (hα i (x i))) ?_
        split_ifs <;> norm_num
      have hzi : 0 ≤ finiteEmpiricalAggregate N G.weights .I (fun i ↦ α i t) x j := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
        refine mul_nonneg (mul_nonneg (G.weights_mem i j).1 (hα i (x i))) ?_
        split_ifs <;> norm_num
      exact transitionRate_nonneg_of_ne (hβS j) (hβK j) (hβI j) hμK hμI (hα j (x j)) hzk hzi
        hxj
  · rw [ite_eq_right hupd]

/-- Admissibility of a single player's Markovian feedback control `ctrl : ℝ → SKIRState → ℝ` in
the finite `N`-player game: continuous in time on `[0, T]` and taking values in `[0, Abar]`. -/
def IsAdmissiblePlayerControl {N : ℕ} (G : FiniteNetworkGame N) (ctrl : ℝ → SKIRState → ℝ) :
    Prop :=
  (∀ e, ContinuousOn (fun t ↦ ctrl t e) (Icc 0 G.horizon)) ∧
    ∀ t ∈ Icc 0 G.horizon, ∀ e, ctrl t e ∈ Icc 0 G.controlBound

/-- Admissibility of a full `N`-player Markovian feedback strategy profile. -/
def IsAdmissibleFiniteControl {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) : Prop :=
  ∀ j, IsAdmissiblePlayerControl G (α j)

/-- Forward Kolmogorov ODE satisfied by the joint law `P(t, x)` of the `N`-player continuous-time
Markov chain starting from the product distribution `∏ j, G.initDist j (x j)`. -/
def IsFiniteJointTrajectory {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (P : ℝ → (Fin N → SKIRState) → ℝ) : Prop :=
  (∀ x, ContinuousOn (fun t ↦ P t x) (Icc 0 G.horizon)) ∧
  (∀ x, P 0 x = ∏ j : Fin N, G.initDist j (x j)) ∧
  (∀ t ∈ Ioo 0 G.horizon, ∀ x,
    HasDerivAt (fun s ↦ P s x)
      (∑ y : Fin N → SKIRState, P t y * finiteJointRate G α t y x) t)

private lemma continuousOn_sum_finset {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {S : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_transitionRate {S : Set ℝ} {βS βK βI μK μI : ℝ}
    {α zK zI : ℝ → ℝ} (hα : ContinuousOn α S) (hzK : ContinuousOn zK S)
    (hzI : ContinuousOn zI S) (e₁ e₂ : SKIRState) :
    ContinuousOn (fun t ↦ transitionRate βS βK βI μK μI (α t) (zK t) (zI t) e₁ e₂) S := by
  cases e₁ <;> cases e₂ <;> simp only [transitionRate]
  · exact ((continuousOn_const.mul hα).mul hzK).add
      ((continuousOn_const.mul hα).mul hzI) |>.neg
  · exact (continuousOn_const.mul hα).mul hzK
  · exact (continuousOn_const.mul hα).mul hzI
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (((continuousOn_const.mul hα).mul hzI).add continuousOn_const).neg
  · exact (continuousOn_const.mul hα).mul hzI
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (continuousOn_const.mul hα).mul hzK
  · exact (((continuousOn_const.mul hα).mul hzK).add continuousOn_const).neg
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const

private noncomputable def finiteJointField {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin N → SKIRState)) :
    EuclideanSpace ℝ (Fin N → SKIRState) :=
  WithLp.toLp 2 (fun x ↦ ∑ y : Fin N → SKIRState, p y * finiteJointRate G α t y x)

private theorem continuousOn_finiteEmpiricalAggregate {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (hα : IsAdmissibleFiniteControl G α)
    (target : SKIRState) (x : Fin N → SKIRState) (j : Fin N) :
    ContinuousOn (fun t ↦ finiteEmpiricalAggregate N G.weights target (fun i ↦ α i t) x j)
      (Icc 0 G.horizon) := by
  refine continuousOn_const.mul (continuousOn_sum_finset fun i _ ↦ ?_)
  exact (continuousOn_const.mul ((hα i).1 (x i))).mul continuousOn_const

private theorem continuousOn_finiteJointRate {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (hα : IsAdmissibleFiniteControl G α)
    (x x' : Fin N → SKIRState) :
    ContinuousOn (fun t ↦ finiteJointRate G α t x x') (Icc 0 G.horizon) := by
  have hoff : ∀ y z : Fin N → SKIRState,
      ContinuousOn (fun t ↦ finiteJointOffDiagRate G α t y z) (Icc 0 G.horizon) := by
    intro y z
    refine continuousOn_sum_finset fun j _ ↦ ?_
    by_cases hupd : z = Function.update y j (z j)
    · have heq : (fun t ↦ if z = Function.update y j (z j) then
          transitionRate (G.βS j) (G.βK j) (G.βI j) G.μK G.μI (α j t (y j))
            (finiteEmpiricalAggregate N G.weights .K (fun i ↦ α i t) y j)
            (finiteEmpiricalAggregate N G.weights .I (fun i ↦ α i t) y j)
            (y j) (z j) else 0) = fun t ↦
          transitionRate (G.βS j) (G.βK j) (G.βI j) G.μK G.μI (α j t (y j))
            (finiteEmpiricalAggregate N G.weights .K (fun i ↦ α i t) y j)
            (finiteEmpiricalAggregate N G.weights .I (fun i ↦ α i t) y j)
            (y j) (z j) := by
        ext t
        rw [ite_eq_left hupd]
      rw [heq]
      exact continuousOn_transitionRate ((hα j).1 (y j))
        (continuousOn_finiteEmpiricalAggregate G α hα .K y j)
        (continuousOn_finiteEmpiricalAggregate G α hα .I y j) (y j) (z j)
    · have heq : (fun t ↦ if z = Function.update y j (z j) then
          transitionRate (G.βS j) (G.βK j) (G.βI j) G.μK G.μI (α j t (y j))
            (finiteEmpiricalAggregate N G.weights .K (fun i ↦ α i t) y j)
            (finiteEmpiricalAggregate N G.weights .I (fun i ↦ α i t) y j)
            (y j) (z j) else 0) = fun _ ↦ 0 := by
        ext t
        rw [ite_eq_right hupd]
      rw [heq]
      exact continuousOn_const
  by_cases hxx' : x' = x
  · subst hxx'
    have hdiag : (fun t ↦ finiteJointRate G α t x' x') =
        fun t ↦ -∑ y ∈ Finset.univ.erase x', finiteJointOffDiagRate G α t x' y := by
      ext t
      simp [finiteJointRate]
    rw [hdiag]
    exact (continuousOn_sum_finset fun y _ ↦ hoff x' y).neg
  · have hoff_eq : (fun t ↦ finiteJointRate G α t x x') =
        fun t ↦ finiteJointOffDiagRate G α t x x' := by
      ext t
      simp [finiteJointRate, hxx']
    rw [hoff_eq]
    exact hoff x x'

private theorem isProbability_finiteJointInit {N : ℕ} (G : FiniteNetworkGame N)
    (hinit : ∀ j, IsStateDist (G.initDist j)) :
    (∀ x : Fin N → SKIRState, 0 ≤ ∏ j : Fin N, G.initDist j (x j)) ∧
      ∑ x : Fin N → SKIRState, ∏ j : Fin N, G.initDist j (x j) = 1 := by
  refine ⟨fun x ↦ Finset.prod_nonneg fun j _ ↦ (hinit j).nonneg (x j), ?_⟩
  rw [← Fintype.prod_sum (fun j e ↦ G.initDist j e)]
  exact Finset.prod_eq_one fun j _ ↦ (hinit j).sum_eq_one

private theorem finiteJointField_lipschitz {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (hα : IsAdmissibleFiniteControl G α) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 G.horizon,
      LipschitzOnWith L (finiteJointField G α t)
        (ODE.boxCube (Fin N → SKIRState) 0 1) := by
  let S : Finset ((Fin N → SKIRState) × (Fin N → SKIRState)) := Finset.univ
  have hbound : ∀ x y : Fin N → SKIRState, ∃ C : ℝ, ∀ t ∈ Icc 0 G.horizon,
      |finiteJointRate G α t y x| ≤ C := by
    intro x y
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := G.horizon)).exists_bound_of_continuousOn
      (continuousOn_finiteJointRate G α hα y x)
    exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
  choose C hC using hbound
  let K : ℝ := ∑ q ∈ S, max (C q.1 q.2) 0
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  let M : ℝ := (Fintype.card (Fin N → SKIRState) : ℝ) * K
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hK0
  refine ⟨M.toNNReal, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM0,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord (x : Fin N → SKIRState) :
      |finiteJointField G α t u x - finiteJointField G α t v x| ≤ K * ‖u - v‖ := by
    have hdiff : finiteJointField G α t u x - finiteJointField G α t v x =
        ∑ y : Fin N → SKIRState, (u y - v y) * finiteJointRate G α t y x := by
      simp only [finiteJointField, PiLp.toLp_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    calc |∑ y : Fin N → SKIRState, (u y - v y) * finiteJointRate G α t y x|
      _ ≤ ∑ y : Fin N → SKIRState, |(u y - v y) * finiteJointRate G α t y x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin N → SKIRState, ‖u - v‖ * max (C x y) 0 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ ((hC x y t ht).trans (le_max_left _ _)) (abs_nonneg _)
            (norm_nonneg _)
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) y
      _ = (∑ y : Fin N → SKIRState, max (C x y) 0) * ‖u - v‖ := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ K * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have himg : ∑ y : Fin N → SKIRState, max (C x y) 0 =
              ∑ q ∈ Finset.image (fun y : Fin N → SKIRState ↦ (x, y)) Finset.univ,
                max (C q.1 q.2) 0 := by
            symm
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact (Prod.mk.inj hab).2
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ ↦ le_max_right _ _)
  have hsq : ∑ x : Fin N → SKIRState,
      (finiteJointField G α t u x - finiteJointField G α t v x) ^ 2 ≤
      (Fintype.card (Fin N → SKIRState) : ℝ) * (K * ‖u - v‖) ^ 2 := by
    calc ∑ x : Fin N → SKIRState,
          (finiteJointField G α t u x - finiteJointField G α t v x) ^ 2
      _ ≤ ∑ _x : Fin N → SKIRState, (K * ‖u - v‖) ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (finiteJointField G α t u x -
            finiteJointField G α t v x), hcoord x]) (hcoord x)
      _ = (Fintype.card (Fin N → SKIRState) : ℝ) * (K * ‖u - v‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∑ x : Fin N → SKIRState,
        (finiteJointField G α t u x - finiteJointField G α t v x) ^ 2
    _ ≤ (Fintype.card (Fin N → SKIRState) : ℝ) * (K * ‖u - v‖) ^ 2 := hsq
    _ ≤ ((Fintype.card (Fin N → SKIRState) : ℝ) * K) ^ 2 * ‖u - v‖ ^ 2 := by
        have hcard : (1 : ℝ) ≤ (Fintype.card (Fin N → SKIRState) : ℝ) := by
          have : 0 < Fintype.card (Fin N → SKIRState) := Fintype.card_pos
          exact_mod_cast this
        have hcard2 : (Fintype.card (Fin N → SKIRState) : ℝ) ≤
            (Fintype.card (Fin N → SKIRState) : ℝ) ^ 2 := by
          rw [sq]
          exact le_mul_of_one_le_left (by positivity) hcard
        rw [mul_pow, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard2 (mul_nonneg (sq_nonneg K) (sq_nonneg ‖u - v‖))

/-- For any admissible feedback profile `α`, nonnegative interaction/forgetting rates, and
valid player initial distributions, the `N`-player forward Kolmogorov ODE admits a unique
probability-simplex trajectory on `[0, G.horizon]`. -/
theorem existsUnique_finiteJointTrajectory {N : ℕ} (G : FiniteNetworkGame N)
    (hT : 0 ≤ G.horizon) (hβS : ∀ j, 0 ≤ G.βS j) (hβK : ∀ j, 0 ≤ G.βK j)
    (hβI : ∀ j, 0 ≤ G.βI j) (hμK : 0 ≤ G.μK) (hμI : 0 ≤ G.μI)
    (hinit : ∀ j, IsStateDist (G.initDist j))
    {α : Fin N → ℝ → SKIRState → ℝ} (hα : IsAdmissibleFiniteControl G α) :
    ∃ P : ℝ → (Fin N → SKIRState) → ℝ,
      IsFiniteJointTrajectory G α P ∧
      (∀ t ∈ Icc 0 G.horizon,
        (∀ x, 0 ≤ P t x) ∧ ∑ x : Fin N → SKIRState, P t x = 1) ∧
      ∀ Q : ℝ → (Fin N → SKIRState) → ℝ,
        IsFiniteJointTrajectory G α Q →
        (∀ t ∈ Ioo 0 G.horizon, ∀ x, Q t x ∈ Icc (0 : ℝ) 1) →
        ∀ t ∈ Icc 0 G.horizon, ∀ x, Q t x = P t x := by
  let x₀ : EuclideanSpace ℝ (Fin N → SKIRState) :=
    WithLp.toLp 2 (fun x ↦ ∏ j : Fin N, G.initDist j (x j))
  have hprob := isProbability_finiteJointInit G hinit
  have hx₀ : x₀ ∈ ODE.massSimplex (Fin N → SKIRState) 1 := ⟨hprob.1, hprob.2⟩
  obtain ⟨L, hL⟩ := finiteJointField_lipschitz G α hα
  have hv_cont : ∀ p ∈ ODE.boxCube (Fin N → SKIRState) 0 1,
      ContinuousOn (fun t ↦ finiteJointField G α t p) (Icc 0 G.horizon) := by
    intro p _
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro x
    exact continuousOn_sum_finset fun y _ ↦
      continuousOn_const.mul (continuousOn_finiteJointRate G α hα y x)
  have hv_cons : ∀ t ∈ Icc 0 G.horizon, ∀ p ∈ ODE.boxCube (Fin N → SKIRState) 0 1,
      ∑ x : Fin N → SKIRState, finiteJointField G α t p x = 0 := by
    intro t _ p _
    simp only [finiteJointField, PiLp.toLp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [← Finset.mul_sum, sum_finiteJointRate_eq_zero, mul_zero]
  have hv_inward : ∀ t ∈ Icc 0 G.horizon, ∀ p ∈ ODE.boxCube (Fin N → SKIRState) 0 1,
      ∀ x, p x = 0 → 0 ≤ finiteJointField G α t p x := by
    intro t ht p hp x hpx
    simp only [finiteJointField, PiLp.toLp_apply]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      rw [hpx, zero_mul]
    · exact mul_nonneg (hp y).1
        (finiteJointRate_nonneg_of_ne G hβS hβK hβI hμK hμI
          (fun j e ↦ ((hα j).2 t ht e).1) hyx)
  obtain ⟨u, hu_cont, hu_0, hu_simp, _, hu_dIoo, hu_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc hT zero_le_one hx₀ hv_cont hL hv_cons hv_inward
  refine ⟨fun t x ↦ u t x, ⟨fun x ↦ (PiLp.continuous_apply 2 _ x).comp_continuousOn hu_cont,
    fun x ↦ by simpa [x₀] using congrFun (congrArg WithLp.ofLp hu_0) x,
    fun t ht x ↦ ?_⟩, fun t ht ↦ hu_simp t ht, fun Q hQ hQbox t ht x ↦ ?_⟩
  · have hd := (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hu_dIoo t ht)
    exact (hasDerivAt_pi.mp hd) x
  · let q : ℝ → EuclideanSpace ℝ (Fin N → SKIRState) := fun t ↦ WithLp.toLp 2 (Q t)
    have hq_cont : ContinuousOn q (Icc 0 G.horizon) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hQ.1)
    have hq_0 : q 0 = x₀ := by
      ext x
      exact hQ.2.1 x
    have hq_box : ∀ s ∈ Ioo 0 G.horizon, q s ∈ ODE.boxCube (Fin N → SKIRState) 0 1 :=
      fun s hs x ↦ hQbox s hs x
    have hq_deriv : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt q (finiteJointField G α s (q s)) s := by
      intro s hs
      have hpi : HasDerivAt Q (fun x ↦ ∑ y, Q s y * finiteJointRate G α s y x) s :=
        hasDerivAt_pi.mpr (hQ.2.2 s hs)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi
    exact congrFun (congrArg WithLp.ofLp (hu_uniq q hq_cont hq_0 hq_box hq_deriv ht)) x

/-- The canonical joint `N`-player Markov chain state distribution `P(t, x)` under feedback
strategy profile `α`, defined as the forward Kolmogorov trajectory when it exists. -/
def finiteJointTrajectory {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) : ℝ → (Fin N → SKIRState) → ℝ := by
  classical
  exact if h : ∃ P, IsFiniteJointTrajectory G α P ∧
      ∀ t ∈ Icc 0 G.horizon, (∀ x, 0 ≤ P t x) ∧ ∑ x, P t x = 1
  then Classical.choose h
  else fun _ x ↦ ∏ j : Fin N, G.initDist j (x j)

/-- Under the standing nonnegativity and admissibility hypotheses, `finiteJointTrajectory` solves
the `N`-player forward Kolmogorov ODE and stays in the joint probability simplex. -/
theorem finiteJointTrajectory_spec {N : ℕ} (G : FiniteNetworkGame N)
    (hT : 0 ≤ G.horizon) (hβS : ∀ j, 0 ≤ G.βS j) (hβK : ∀ j, 0 ≤ G.βK j)
    (hβI : ∀ j, 0 ≤ G.βI j) (hμK : 0 ≤ G.μK) (hμI : 0 ≤ G.μI)
    (hinit : ∀ j, IsStateDist (G.initDist j))
    {α : Fin N → ℝ → SKIRState → ℝ} (hα : IsAdmissibleFiniteControl G α) :
    IsFiniteJointTrajectory G α (finiteJointTrajectory G α) ∧
      ∀ t ∈ Icc 0 G.horizon,
        (∀ x, 0 ≤ finiteJointTrajectory G α t x) ∧
          ∑ x : Fin N → SKIRState, finiteJointTrajectory G α t x = 1 := by
  classical
  obtain ⟨P, hP, hPsimp, -⟩ :=
    existsUnique_finiteJointTrajectory G hT hβS hβK hβI hμK hμI hinit hα
  have hex : ∃ P', IsFiniteJointTrajectory G α P' ∧
      ∀ t ∈ Icc 0 G.horizon, (∀ x, 0 ≤ P' t x) ∧ ∑ x, P' t x = 1 := ⟨P, hP, hPsimp⟩
  have hchoose := Classical.choose_spec hex
  have hdef : finiteJointTrajectory G α = Classical.choose hex := by
    rw [finiteJointTrajectory, dite_eq_left hex]
  rw [hdef]
  exact hchoose

/-- Expected total cost `J^{j, N}(α^j ; α^{-j})` of player `j` in the finite `N`-player
Markovian network game under strategy profile `α`. -/
def finiteExpectedCost {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (j : Fin N) : ℝ :=
  let P := finiteJointTrajectory G α
  (∫ t in (0 : ℝ)..G.horizon,
    ∑ x : Fin N → SKIRState, P t x * runningCost G.lamK G.lamI t (x j) (α j t (x j))) +
    ∑ x : Fin N → SKIRState, P G.horizon x * terminalCost (G.terminalPenalty j) (x j)

/-- Defining equality for `finiteExpectedCost`. -/
theorem finiteExpectedCost_def {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) (j : Fin N) :
    finiteExpectedCost G α j =
      (∫ t in (0 : ℝ)..G.horizon,
        ∑ x : Fin N → SKIRState,
          finiteJointTrajectory G α t x * runningCost G.lamK G.lamI t (x j) (α j t (x j))) +
        ∑ x : Fin N → SKIRState,
          finiteJointTrajectory G α G.horizon x * terminalCost (G.terminalPenalty j) (x j) :=
  rfl

/-- An admissible `N`-player feedback strategy profile `α` is an `N`-player Nash equilibrium if
no player `i` can strictly reduce their expected cost by a unilateral admissible deviation
`ctrl`. -/
def IsFinitePlayerNashEquilibrium {N : ℕ} (G : FiniteNetworkGame N)
    (α : Fin N → ℝ → SKIRState → ℝ) : Prop :=
  IsAdmissibleFiniteControl G α ∧
    ∀ i : Fin N, ∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissiblePlayerControl G ctrl →
      finiteExpectedCost G α i ≤ finiteExpectedCost G (Function.update α i ctrl) i

/-! ## Continuum Graphon Game Model -/

/-- The continuum graphon SKIR rumor-propagation game on the agent index space `I = [0, 1]`
equipped with Lebesgue probability measure and a graphon
`TauCeti.DenseGraphLimits.Graphon I volume`. -/
@[ext]
structure GraphonRumorGame where
  /-- Time horizon `T`. -/
  horizon : ℝ
  /-- Upper bound `Abar` on admissible communication rates. -/
  controlBound : ℝ
  /-- Underlying symmetric `[0, 1]`-valued continuum graphon on `I = unitInterval`. -/
  graphon : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)
  /-- Agent-dependent base meeting intensity in state `S`. -/
  βS : I → ℝ
  /-- Agent-dependent base meeting intensity in state `K`. -/
  βK : I → ℝ
  /-- Agent-dependent base meeting intensity in state `I`. -/
  βI : I → ℝ
  /-- Agent-dependent forgetting rate from `K` to `R`. -/
  μK : I → ℝ
  /-- Agent-dependent forgetting rate from `I` to `R`. -/
  μI : I → ℝ
  /-- Regulator reward function for state `K`. -/
  lamK : ℝ → ℝ
  /-- Regulator target communication rate for state `I`. -/
  lamI : ℝ → ℝ
  /-- Agent-specific terminal penalty `c^x` in state `I`. -/
  terminalPenalty : I → ℝ
  /-- Initial compartment distribution `p_0^x` for each agent `x ∈ I`. -/
  initDist : I → SKIRState → ℝ

/-- Convenience constructor for a `GraphonRumorGame` with spatially homogeneous base meeting rates
and forgetting rates across `I`. -/
def GraphonRumorGame.ofConstRates (horizon controlBound : ℝ)
    (graphon : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (terminalPenalty : I → ℝ)
    (initDist : I → SKIRState → ℝ) : GraphonRumorGame where
  horizon := horizon
  controlBound := controlBound
  graphon := graphon
  βS := fun _ ↦ βS
  βK := fun _ ↦ βK
  βI := fun _ ↦ βI
  μK := fun _ ↦ μK
  μI := fun _ ↦ μI
  lamK := lamK
  lamI := lamI
  terminalPenalty := terminalPenalty
  initDist := initDist

/-- Defining equality for `GraphonRumorGame.ofConstRates`. -/
theorem GraphonRumorGame.ofConstRates_def (horizon controlBound : ℝ)
    (graphon : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (terminalPenalty : I → ℝ)
    (initDist : I → SKIRState → ℝ) :
    GraphonRumorGame.ofConstRates horizon controlBound graphon βS βK βI μK μI lamK lamI
        terminalPenalty initDist =
      ⟨horizon, controlBound, graphon, fun _ ↦ βS, fun _ ↦ βK, fun _ ↦ βI,
        fun _ ↦ μK, fun _ ↦ μI, lamK, lamI, terminalPenalty, initDist⟩ := rfl

/-- General graphon aggregate `Z_t^{α, x} = ∫_I w(x, y) E[K(α_t^y, X_t^{α, y})] dy` for an
interaction kernel `K(a, e)`. -/
def generalGraphonAggregate
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (K : ℝ → SKIRState → ℝ) (α : I → SKIRState → ℝ) (p : I → SKIRState → ℝ) (x : I) : ℝ :=
  ∫ y : I, W x y * (∑ e : SKIRState, K (α y e) e * p y e)

/-- Graphon weighted aggregate `Z_{t, I}^{α, x}` of agents in compartment `I`. -/
def graphonAggregateI
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) : ℝ :=
  ∫ y : I, W x y * α y t .I * p y t .I

/-- Graphon weighted aggregate `Z_{t, K}^{α, x}` of agents in compartment `K`. -/
def graphonAggregateK
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) : ℝ :=
  ∫ y : I, W x y * α y t .K * p y t .K

/-- Defining equality for `generalGraphonAggregate`. -/
theorem generalGraphonAggregate_def
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (K : ℝ → SKIRState → ℝ) (α : I → SKIRState → ℝ) (p : I → SKIRState → ℝ) (x : I) :
    generalGraphonAggregate W K α p x =
      ∫ y : I, W x y * (∑ e : SKIRState, K (α y e) e * p y e) := rfl

/-- Defining equality for `graphonAggregateI`. -/
theorem graphonAggregateI_def
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateI W α p t x = ∫ y : I, W x y * α y t .I * p y t .I := rfl

/-- Defining equality for `graphonAggregateK`. -/
theorem graphonAggregateK_def
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateK W α p t x = ∫ y : I, W x y * α y t .K * p y t .K := rfl

/-- `graphonAggregateI` specializes `generalGraphonAggregate` to the kernel
`K(a, e) = a * 1_{e = I}`. -/
theorem graphonAggregateI_eq_general
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateI W α p t x =
      generalGraphonAggregate W (fun a e ↦ if e = .I then a else 0)
        (fun y ↦ α y t) (fun y ↦ p y t) x := by
  simp only [graphonAggregateI, generalGraphonAggregate, SKIRState.sum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_assoc]

/-- `graphonAggregateK` specializes `generalGraphonAggregate` to the kernel
`K(a, e) = a * 1_{e = K}`. -/
theorem graphonAggregateK_eq_general
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (α : I → ℝ → SKIRState → ℝ) (p : I → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateK W α p t x =
      generalGraphonAggregate W (fun a e ↦ if e = .K then a else 0)
        (fun y ↦ α y t) (fun y ↦ p y t) x := by
  simp only [graphonAggregateK, generalGraphonAggregate, SKIRState.sum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_assoc]

/-- Admissibility of a continuum agent's Markovian feedback control `ctrl : ℝ → SKIRState → ℝ`:
continuous in time on `[0, T]` and bounded in `[0, Abar]`. -/
def IsAdmissibleControl (G : GraphonRumorGame) (ctrl : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ ctrl t e) (Icc 0 G.horizon)) ∧
    ∀ t ∈ Icc 0 G.horizon, ∀ e, ctrl t e ∈ Icc 0 G.controlBound

/-- Admissibility of a population feedback strategy profile `α : I → ℝ → SKIRState → ℝ`:
each agent's control is admissible and the slice `x ↦ α x t e` is measurable for each
`(t, e)`. -/
def IsAdmissibleProfile (G : GraphonRumorGame) (α : I → ℝ → SKIRState → ℝ) : Prop :=
  (∀ x, IsAdmissibleControl G (α x)) ∧
    ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun x ↦ α x t e)

/-- Forward Kolmogorov ODE satisfied by agent `x`'s compartment distribution trajectory
`p : ℝ → SKIRState → ℝ` given aggregate curves `zK`, `zI` and feedback control `ctrl`. -/
def IsAgentStateTrajectory (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) (p : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ p t e) (Icc 0 G.horizon)) ∧
  (∀ e, p 0 e = G.initDist x e) ∧
  (∀ t ∈ Ioo 0 G.horizon, ∀ e,
    HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) (ctrl t) (zK t) (zI t)
        (p t) e) t)

private noncomputable def agentDriftField (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) (t : ℝ) (p : EuclideanSpace ℝ SKIRState) :
    EuclideanSpace ℝ SKIRState :=
  WithLp.toLp 2 (kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
    (ctrl t) (zK t) (zI t) p)

private theorem continuousOn_agentDriftField (G : GraphonRumorGame) (x : I) {zK zI : ℝ → ℝ}
    (hzK : ContinuousOn zK (Icc 0 G.horizon)) (hzI : ContinuousOn zI (Icc 0 G.horizon))
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl)
    (p : EuclideanSpace ℝ SKIRState) :
    ContinuousOn (fun t ↦ agentDriftField G x zK zI ctrl t p) (Icc 0 G.horizon) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro e
  refine continuousOn_sum_finset fun e' _ ↦ continuousOn_const.mul ?_
  exact continuousOn_transitionRate (hctrl.1 e') hzK hzI e' e

private theorem lipschitz_agentDriftField (G : GraphonRumorGame) (x : I) {zK zI : ℝ → ℝ}
    (hzK : ContinuousOn zK (Icc 0 G.horizon)) (hzI : ContinuousOn zI (Icc 0 G.horizon))
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 G.horizon,
      LipschitzOnWith L (agentDriftField G x zK zI ctrl t) (ODE.boxCube SKIRState 0 1) := by
  have hQcont : ∀ e₁ e₂ : SKIRState, ContinuousOn
      (fun t ↦ transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
        (ctrl t e₁) (zK t) (zI t) e₁ e₂) (Icc 0 G.horizon) := fun e₁ e₂ ↦
    continuousOn_transitionRate (hctrl.1 e₁) hzK hzI e₁ e₂
  have hbound : ∀ e₁ e₂ : SKIRState, ∃ C : ℝ, ∀ t ∈ Icc 0 G.horizon,
      |transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
        (ctrl t e₁) (zK t) (zI t) e₁ e₂| ≤ C := by
    intro e₁ e₂
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := G.horizon)).exists_bound_of_continuousOn
      (hQcont e₁ e₂)
    exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
  choose C hC using hbound
  let K : ℝ := ∑ q ∈ (Finset.univ : Finset (SKIRState × SKIRState)), max (C q.1 q.2) 0
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  let M : ℝ := 4 * K
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) hK0
  refine ⟨M.toNNReal, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM0,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord (e : SKIRState) :
      |agentDriftField G x zK zI ctrl t u e - agentDriftField G x zK zI ctrl t v e| ≤
        K * ‖u - v‖ := by
    have hdiff :
        agentDriftField G x zK zI ctrl t u e - agentDriftField G x zK zI ctrl t v e =
        ∑ e' : SKIRState, (u e' - v e') *
          transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
            (ctrl t e') (zK t) (zI t) e' e := by
      simp only [agentDriftField, kolmogorovDrift, PiLp.toLp_apply, sub_mul,
        Finset.sum_sub_distrib]
    rw [hdiff]
    calc |∑ e' : SKIRState, (u e' - v e') *
          transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
            (ctrl t e') (zK t) (zI t) e' e|
      _ ≤ ∑ e' : SKIRState, |(u e' - v e') *
          transitionRate (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
            (ctrl t e') (zK t) (zI t) e' e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e' : SKIRState, ‖u - v‖ * max (C e' e) 0 := by
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ ((hC e' e t ht).trans (le_max_left _ _)) (abs_nonneg _)
            (norm_nonneg _)
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) e'
      _ = (∑ e' : SKIRState, max (C e' e) 0) * ‖u - v‖ := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ K * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have himg : ∑ e' : SKIRState, max (C e' e) 0 =
              ∑ q ∈ Finset.image (fun e' : SKIRState ↦ (e', e)) Finset.univ,
                max (C q.1 q.2) 0 := by
            symm
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact (Prod.mk.inj hab).1
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ ↦ le_max_right _ _)
  have hsq : ∑ e : SKIRState,
      (agentDriftField G x zK zI ctrl t u e - agentDriftField G x zK zI ctrl t v e) ^ 2 ≤
      4 * (K * ‖u - v‖) ^ 2 := by
    calc ∑ e : SKIRState,
          (agentDriftField G x zK zI ctrl t u e - agentDriftField G x zK zI ctrl t v e) ^ 2
      _ ≤ ∑ _e : SKIRState, (K * ‖u - v‖) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (agentDriftField G x zK zI ctrl t u e -
            agentDriftField G x zK zI ctrl t v e), hcoord e]) (hcoord e)
      _ = 4 * (K * ‖u - v‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
  calc ∑ e : SKIRState,
        (agentDriftField G x zK zI ctrl t u e - agentDriftField G x zK zI ctrl t v e) ^ 2
    _ ≤ 4 * (K * ‖u - v‖) ^ 2 := hsq
    _ ≤ (4 * K) ^ 2 * ‖u - v‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_assoc]
        nlinarith [sq_nonneg (K * ‖u - v‖)]

/-- Well-posedness of the agent-level forward Kolmogorov ODE: given nonnegative parameters,
continuous nonnegative aggregates `zK`, `zI`, an admissible control `ctrl`, and an initial state
distribution `G.initDist x`, there exists a unique simplex-valued solution on `[0, G.horizon]`. -/
theorem existsUnique_agentStateTrajectory (G : GraphonRumorGame) (x : I)
    (hT : 0 ≤ G.horizon) (hβS : 0 ≤ G.βS x) (hβK : 0 ≤ G.βK x) (hβI : 0 ≤ G.βI x)
    (hμK : 0 ≤ G.μK x) (hμI : 0 ≤ G.μI x) (hinit : IsStateDist (G.initDist x))
    {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl) :
    ∃ p : ℝ → SKIRState → ℝ,
      IsAgentStateTrajectory G x zK zI ctrl p ∧
      (∀ t ∈ Icc 0 G.horizon, IsStateDist (p t)) ∧
      ∀ q : ℝ → SKIRState → ℝ,
        IsAgentStateTrajectory G x zK zI ctrl q →
        (∀ t ∈ Ioo 0 G.horizon, ∀ e, q t e ∈ Icc (0 : ℝ) 1) →
        ∀ t ∈ Icc 0 G.horizon, ∀ e, q t e = p t e := by
  let x₀ : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (G.initDist x)
  have hx₀ : x₀ ∈ ODE.massSimplex SKIRState 1 := ⟨hinit.nonneg, hinit.sum_eq_one⟩
  obtain ⟨L, hL⟩ := lipschitz_agentDriftField G x hzK_cont hzI_cont hctrl
  have hv_cont : ∀ p ∈ ODE.boxCube SKIRState 0 1,
      ContinuousOn (fun t ↦ agentDriftField G x zK zI ctrl t p) (Icc 0 G.horizon) :=
    fun p _ ↦ continuousOn_agentDriftField G x hzK_cont hzI_cont hctrl p
  have hv_cons : ∀ t ∈ Icc 0 G.horizon, ∀ p ∈ ODE.boxCube SKIRState 0 1,
      ∑ e : SKIRState, agentDriftField G x zK zI ctrl t p e = 0 := by
    intro t _ p _
    exact sum_kolmogorovDrift_eq_zero (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
      (ctrl t) (zK t) (zI t) p
  have hv_inward : ∀ t ∈ Icc 0 G.horizon, ∀ p ∈ ODE.boxCube SKIRState 0 1,
      ∀ e, p e = 0 → 0 ≤ agentDriftField G x zK zI ctrl t p e := by
    intro t ht p hp e hpe
    exact kolmogorovDrift_nonneg_of_eq_zero hβS hβK hβI hμK hμI
      (fun e' ↦ (hctrl.2 t ht e').1) (hzK_nonneg t ht) (hzI_nonneg t ht)
      (fun e' ↦ (hp e').1) hpe
  obtain ⟨u, hu_cont, hu_0, hu_simp, _, hu_dIoo, hu_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc hT zero_le_one hx₀ hv_cont hL hv_cons hv_inward
  refine ⟨fun t e ↦ u t e, ⟨fun e ↦ (PiLp.continuous_apply 2 _ e).comp_continuousOn hu_cont,
    fun e ↦ by simpa [x₀] using congrFun (congrArg WithLp.ofLp hu_0) e,
    fun t ht e ↦ ?_⟩, fun t ht ↦ hu_simp t ht, fun q hq hqbox t ht e ↦ ?_⟩
  · have hd := (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hu_dIoo t ht)
    exact (hasDerivAt_pi.mp hd) e
  · let w : ℝ → EuclideanSpace ℝ SKIRState := fun t ↦ WithLp.toLp 2 (q t)
    have hw_cont : ContinuousOn w (Icc 0 G.horizon) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hq.1)
    have hw_0 : w 0 = x₀ := by ext e; exact hq.2.1 e
    have hw_box : ∀ s ∈ Ioo 0 G.horizon, w s ∈ ODE.boxCube SKIRState 0 1 :=
      fun s hs e ↦ hqbox s hs e
    have hw_deriv : ∀ s ∈ Ioo 0 G.horizon,
        HasDerivAt w (agentDriftField G x zK zI ctrl s (w s)) s := fun s hs ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_pi.mpr (hq.2.2 s hs))
    exact congrFun (congrArg WithLp.ofLp (hu_uniq w hw_cont hw_0 hw_box hw_deriv ht)) e

/-- The canonical forward Kolmogorov trajectory `p^{ctrl, x}` for agent `x` under aggregate curves
`zK`, `zI` and feedback control `ctrl`. -/
def agentStateTrajectory (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) : ℝ → SKIRState → ℝ := by
  classical
  exact if h : ∃ p, IsAgentStateTrajectory G x zK zI ctrl p ∧
      ∀ t ∈ Icc 0 G.horizon, IsStateDist (p t)
  then Classical.choose h
  else fun _ ↦ G.initDist x

/-- Under the standing hypotheses, `agentStateTrajectory` satisfies the forward Kolmogorov ODE
and remains in the probability simplex `IsStateDist` on `[0, G.horizon]`. -/
theorem agentStateTrajectory_spec (G : GraphonRumorGame) (x : I)
    (hT : 0 ≤ G.horizon) (hβS : 0 ≤ G.βS x) (hβK : 0 ≤ G.βK x) (hβI : 0 ≤ G.βI x)
    (hμK : 0 ≤ G.μK x) (hμI : 0 ≤ G.μI x) (hinit : IsStateDist (G.initDist x))
    {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl) :
    IsAgentStateTrajectory G x zK zI ctrl (agentStateTrajectory G x zK zI ctrl) ∧
      ∀ t ∈ Icc 0 G.horizon, IsStateDist (agentStateTrajectory G x zK zI ctrl t) := by
  classical
  obtain ⟨p, hp, hpsimp, -⟩ := existsUnique_agentStateTrajectory G x hT hβS hβK hβI hμK hμI
    hinit hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl
  have hex : ∃ p', IsAgentStateTrajectory G x zK zI ctrl p' ∧
      ∀ t ∈ Icc 0 G.horizon, IsStateDist (p' t) := ⟨p, hp, hpsimp⟩
  have hchoose := Classical.choose_spec hex
  have hdef : agentStateTrajectory G x zK zI ctrl = Classical.choose hex := by
    rw [agentStateTrajectory, dite_eq_left hex]
  rw [hdef]
  exact hchoose

/-- Uniqueness of `agentStateTrajectory`: any simplex-valued forward Kolmogorov solution agrees
with `agentStateTrajectory` on `[0, G.horizon]`. -/
theorem agentStateTrajectory_unique (G : GraphonRumorGame) (x : I)
    (hT : 0 ≤ G.horizon) (hβS : 0 ≤ G.βS x) (hβK : 0 ≤ G.βK x) (hβI : 0 ≤ G.βI x)
    (hμK : 0 ≤ G.μK x) (hμI : 0 ≤ G.μI x) (hinit : IsStateDist (G.initDist x))
    {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl)
    {q : ℝ → SKIRState → ℝ} (hq : IsAgentStateTrajectory G x zK zI ctrl q)
    (hq_simp : ∀ t ∈ Ioo 0 G.horizon, IsStateDist (q t)) :
    ∀ t ∈ Icc 0 G.horizon, ∀ e, q t e = agentStateTrajectory G x zK zI ctrl t e := by
  obtain ⟨p, hp, hpsimp, huniq⟩ := existsUnique_agentStateTrajectory G x hT hβS hβK hβI hμK hμI
    hinit hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl
  have hspec := agentStateTrajectory_spec G x hT hβS hβK hβI hμK hμI hinit
    hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl
  intro t ht e
  have hq_box : ∀ s ∈ Ioo 0 G.horizon, ∀ e', q s e' ∈ Icc (0 : ℝ) 1 :=
    fun s hs e' ↦ ⟨(hq_simp s hs).nonneg e', (hq_simp s hs).le_one e'⟩
  have ha_box : ∀ s ∈ Ioo 0 G.horizon, ∀ e',
      agentStateTrajectory G x zK zI ctrl s e' ∈ Icc (0 : ℝ) 1 :=
    fun s hs e' ↦ ⟨(hspec.2 s (Ioo_subset_Icc_self hs)).nonneg e',
      (hspec.2 s (Ioo_subset_Icc_self hs)).le_one e'⟩
  rw [huniq q hq hq_box t ht e, huniq _ hspec.1 ha_box t ht e]

/-- Expected cost `J^x(ctrl; (zK, zI))` of agent `x` under individual control `ctrl` when facing
population aggregates `zK`, `zI`. -/
def agentExpectedCost (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) : ℝ :=
  let p := agentStateTrajectory G x zK zI ctrl
  (∫ t in (0 : ℝ)..G.horizon,
    ∑ e : SKIRState, p t e * runningCost G.lamK G.lamI t e (ctrl t e)) +
    ∑ e : SKIRState, p G.horizon e * terminalCost (G.terminalPenalty x) e

/-- Defining equality for `agentExpectedCost`. -/
theorem agentExpectedCost_def (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) :
    agentExpectedCost G x zK zI ctrl =
      (∫ t in (0 : ℝ)..G.horizon,
        ∑ e : SKIRState, agentStateTrajectory G x zK zI ctrl t e *
          runningCost G.lamK G.lamI t e (ctrl t e)) +
        ∑ e : SKIRState, agentStateTrajectory G x zK zI ctrl G.horizon e *
          terminalCost (G.terminalPenalty x) e := rfl

/-- Consistency of a strategy profile `α`, distribution flow `p`, and aggregate pair `(zK, zI)`
in the continuum graphon game: `α` is admissible, each `p x` solves agent `x`'s forward
Kolmogorov equation in the probability simplex, and `(zK, zI)` equals the graphon integrals
generated by `(α, p)`. -/
def IsPopulationConsistent (G : GraphonRumorGame) (α : I → ℝ → SKIRState → ℝ)
    (p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ) : Prop :=
  IsAdmissibleProfile G α ∧
  (∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun x ↦ p x t e)) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p x t)) ∧
  (∀ x, IsAgentStateTrajectory G x (zK x) (zI x) (α x) (p x)) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, zI x t = graphonAggregateI G.graphon α p t x) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, zK x t = graphonAggregateK G.graphon α p t x)

/-- Graphon game Nash equilibrium witnessed by explicit consistent distribution and aggregate
flows `(p, zK, zI)`: no agent `x ∈ I` can reduce their expected cost by a unilateral admissible
deviation `ctrl`. -/
def IsGraphonNashEquilibriumWith (G : GraphonRumorGame) (α : I → ℝ → SKIRState → ℝ)
    (p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ) : Prop :=
  IsPopulationConsistent G α p zK zI ∧
    ∀ x : I, ∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissibleControl G ctrl →
      agentExpectedCost G x (zK x) (zI x) (α x) ≤
        agentExpectedCost G x (zK x) (zI x) ctrl

/-- A strategy profile `α` is a graphon game Nash equilibrium if there exist consistent
distribution and aggregate flows `(p, zK, zI)` witnessing unilateral optimality for every
agent `x ∈ I`. -/
def IsGraphonNashEquilibrium (G : GraphonRumorGame) (α : I → ℝ → SKIRState → ℝ) : Prop :=
  ∃ p zK zI, IsGraphonNashEquilibriumWith G α p zK zI

/-- A witnessed graphon Nash equilibrium is a graphon Nash equilibrium. -/
theorem IsGraphonNashEquilibriumWith.isGraphonNashEquilibrium {G : GraphonRumorGame}
    {α : I → ℝ → SKIRState → ℝ} {p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (h : IsGraphonNashEquilibriumWith G α p zK zI) :
    IsGraphonNashEquilibrium G α := ⟨p, zK, zI, h⟩

/-! ## Standing Assumptions and Uniform Cost Bound -/

/-- Part (i) of the standing assumptions: positive horizon, nonnegative control bound,
continuous regulator policies `lamI`, `lamK` on `[0, T]`, and nonnegative measurable game
coefficients and initial probability distributions. -/
def HasStandingBoundsI (G : GraphonRumorGame) : Prop :=
  0 < G.horizon ∧
  0 ≤ G.controlBound ∧
  ContinuousOn G.lamI (Icc 0 G.horizon) ∧
  ContinuousOn G.lamK (Icc 0 G.horizon) ∧
  (∀ x, 0 ≤ G.βS x ∧ 0 ≤ G.βK x ∧ 0 ≤ G.βI x ∧
    0 ≤ G.μK x ∧ 0 ≤ G.μI x ∧ 0 ≤ G.terminalPenalty x) ∧
  (∀ x, IsStateDist (G.initDist x)) ∧
  Measurable G.βS ∧ Measurable G.βK ∧ Measurable G.βI ∧
  Measurable G.μK ∧ Measurable G.μI ∧ Measurable G.terminalPenalty ∧
  ∀ e, Measurable (fun x ↦ G.initDist x e)

/-- Part (ii) of the standing assumptions: `HasStandingBoundsI G` together with Lipschitz
continuity of `lamI` and uniform bounds on `lamK`, `lamI`, `terminalPenalty`, `βS`, `βK`, `βI`,
`μK`, and `μI`. -/
def HasStandingBoundsII (G : GraphonRumorGame)
    (LlamI lamKBar lamIBar cBar βBar μBar : ℝ) : Prop :=
  HasStandingBoundsI G ∧
  0 ≤ LlamI ∧ 0 < lamKBar ∧ 0 < lamIBar ∧ 0 < cBar ∧ 0 < βBar ∧ 0 < μBar ∧
  (∀ t ∈ Icc 0 G.horizon, ∀ t' ∈ Icc 0 G.horizon, |G.lamI t - G.lamI t'| ≤ LlamI * |t - t'|) ∧
  (∀ t ∈ Icc 0 G.horizon, |G.lamK t| ≤ lamKBar ∧ |G.lamI t| ≤ lamIBar) ∧
  (∀ x, G.terminalPenalty x ≤ cBar) ∧
  (∀ x, G.βS x ≤ βBar ∧ G.βK x ≤ βBar ∧ G.βI x ≤ βBar) ∧
  (∀ x, G.μK x ≤ μBar ∧ G.μI x ≤ μBar)

/-- Uniform upper bound `L_f(Abar)` on `|f(t, e, α)|` over `t ∈ [0, T]`, `e : SKIRState`, and
`α ∈ [0, Abar]`. -/
def runningCostBound (lamKBar lamIBar Abar : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) * (lamIBar + Abar) ^ 2) lamKBar + (1 / 2 : ℝ) * (1 + Abar) ^ 2

/-- Defining equality for `runningCostBound`. -/
theorem runningCostBound_def (lamKBar lamIBar Abar : ℝ) :
    runningCostBound lamKBar lamIBar Abar =
      max ((1 / 2 : ℝ) * (lamIBar + Abar) ^ 2) lamKBar + (1 / 2 : ℝ) * (1 + Abar) ^ 2 := rfl

/-- Uniform bound on `|runningCost lamK lamI t e α|` for all `e` and all `α ∈ [0, Abar]`. -/
theorem abs_runningCost_le {lamK lamI : ℝ → ℝ} {t α lamKBar lamIBar Abar : ℝ}
    (hlamKBar : 0 ≤ lamKBar) (hlamK : |lamK t| ≤ lamKBar) (hlamI : |lamI t| ≤ lamIBar)
    (hα : α ∈ Icc 0 Abar) (e : SKIRState) :
    |runningCost lamK lamI t e α| ≤ runningCostBound lamKBar lamIBar Abar := by
  have hα0 : 0 ≤ α := hα.1
  have hαA : α ≤ Abar := hα.2
  have hA0 : 0 ≤ Abar := hα0.trans hαA
  have h1α : |1 - α| ≤ 1 + Abar := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsq_effort : (1 / 2 : ℝ) * (1 - α) ^ 2 ≤ (1 / 2 : ℝ) * (1 + Abar) ^ 2 := by
    have hsq : (1 - α) ^ 2 ≤ (1 + Abar) ^ 2 := by
      rw [← sq_abs (1 - α)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 - α), h1α]) h1α
    linarith
  have hmax0 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + Abar) ^ 2) lamKBar :=
    le_max_of_le_right hlamKBar
  cases e
  · rw [runningCost_S, abs_of_nonneg (by positivity), runningCostBound]
    linarith
  · rw [runningCost_K]
    calc |-lamK t + (1 / 2 : ℝ) * (1 - α) ^ 2|
      _ ≤ |-lamK t| + |(1 / 2 : ℝ) * (1 - α) ^ 2| := abs_add_le _ _
      _ = |lamK t| + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
          have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - α) ^ 2 := by positivity
          rw [abs_neg, abs_of_nonneg hnn]
      _ ≤ lamKBar + (1 / 2 : ℝ) * (1 + Abar) ^ 2 := add_le_add hlamK hsq_effort
      _ ≤ runningCostBound lamKBar lamIBar Abar := by
          rw [runningCostBound]
          exact add_le_add_left (le_max_right _ _) _
  · rw [runningCost_I, abs_of_nonneg (by positivity)]
    have hlamI' : -lamIBar ≤ lamI t ∧ lamI t ≤ lamIBar := abs_le.mp hlamI
    have hdiff : |lamI t - α| ≤ lamIBar + Abar := by
      rw [abs_le]
      exact ⟨by linarith [hlamI'.1, hαA], by linarith [hlamI'.2, hα0]⟩
    have hsq_I : (1 / 2 : ℝ) * (lamI t - α) ^ 2 ≤ (1 / 2 : ℝ) * (lamIBar + Abar) ^ 2 := by
      have hsq : (lamI t - α) ^ 2 ≤ (lamIBar + Abar) ^ 2 := by
        rw [← sq_abs (lamI t - α)]
        exact sq_le_sq' (by linarith [abs_nonneg (lamI t - α), hdiff]) hdiff
      linarith
    rw [runningCostBound]
    exact add_le_add (hsq_I.trans (le_max_left _ _)) hsq_effort
  · rw [runningCost_R, abs_of_nonneg (by positivity), runningCostBound]
    linarith

/-! ## Concrete Non-Vacuity Benchmarks -/

/-- A concrete two-player SKIR network game benchmark with unit interaction weights. -/
def benchmarkFiniteGame : FiniteNetworkGame 2 where
  horizon := 1
  controlBound := 2
  weights := fun _ _ ↦ 1
  weights_symm := fun _ _ ↦ rfl
  weights_mem := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  βS := ![0.4, 0.3]
  βK := ![0.5, 0.4]
  βI := ![0.75, 0.6]
  μK := 0.1
  μI := 0.1
  lamK := fun _ ↦ 1
  lamI := fun _ ↦ 0.25
  terminalPenalty := fun _ ↦ 0
  initDist := fun _ e ↦
    match e with
    | .S => 0.95
    | .K => 0.02
    | .I => 0.03
    | .R => 0

/-- A concrete continuum graphon rumor game benchmark on the constant `1/2`-graphon with
homogeneous rates and initial distribution `(0.95, 0.02, 0.03, 0)`. -/
def benchmarkGraphonGame : GraphonRumorGame :=
  GraphonRumorGame.ofConstRates 1 2
    (TauCeti.DenseGraphLimits.Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩)
    0.4 0.5 0.75 0.1 0.1 (fun _ ↦ 1) (fun _ ↦ 0.25) (fun _ ↦ 0)
    (fun _ e ↦ match e with | .S => 0.95 | .K => 0.02 | .I => 0.03 | .R => 0)

/-- The concrete benchmark `benchmarkGraphonGame` satisfies both `HasStandingBoundsI` and
`HasStandingBoundsII`. -/
theorem benchmarkGraphonGame_hasStandingBounds :
    HasStandingBoundsI benchmarkGraphonGame ∧
      HasStandingBoundsII benchmarkGraphonGame 0 1 1 1 1 1 := by
  have hI : HasStandingBoundsI benchmarkGraphonGame := by
    refine ⟨zero_lt_one, by norm_num [benchmarkGraphonGame, GraphonRumorGame.ofConstRates],
      continuousOn_const, continuousOn_const, ?_, ?_,
      measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, fun e ↦ measurable_const⟩
    · intro x
      dsimp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates]
      norm_num
    · intro x
      refine ⟨fun e ↦ ?_, ?_⟩
      · cases e <;> dsimp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates] <;> norm_num
      · rw [SKIRState.sum_eq]
        norm_num [benchmarkGraphonGame, GraphonRumorGame.ofConstRates]
  refine ⟨hI, hI, le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    fun t _ t' _ ↦ by simp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates],
    fun t _ ↦ by simp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates]; norm_num,
    fun x ↦ by simp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates],
    fun x ↦ by simp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates]; norm_num,
    fun x ↦ by simp [benchmarkGraphonGame, GraphonRumorGame.ofConstRates]; norm_num⟩

end Papers.arxiv_2503_09107
