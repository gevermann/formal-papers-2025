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

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2503_05276.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained Reinforcement Learning, Bellman Operators, and Decomposed Value Iteration

This module formalizes the infinite-horizon average-cost Bellman theory, pre-decision and
post-decision Bellman intertwining, decomposed one-dimensional value-iteration sweeps,
Constrained Reinforcement Learning (CRL) nonlinear value function approximation and temporal
difference dynamics, Robbins--Monro harmonic learning-rate schedules, and resource coupling vs.
decoupling properties of the Dynamic Inventory Routing Problem (`arXiv:2503.05276`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2503_05276.realizationVec`, `Papers.arxiv_2503_05276.jointProb`,
  `Papers.arxiv_2503_05276.isProbWeights_jointProb`: cross-location independent product
  probability distribution over discrete supply and demand support sets.
* `Papers.arxiv_2503_05276.postExpectationOp`, `Papers.arxiv_2503_05276.preMinOp`,
  `Papers.arxiv_2503_05276.preBellmanOp`, `Papers.arxiv_2503_05276.postBellmanOp`,
  `Papers.arxiv_2503_05276.dirpQValue`,
  `Papers.arxiv_2503_05276.dirpQValue_eq_actionCost_add_postExpectationOp`,
  `Papers.arxiv_2503_05276.postExpectationOp_preBellmanOp`,
  `Papers.arxiv_2503_05276.preMinOp_postBellmanOp`,
  `Papers.arxiv_2503_05276.postBellmanOp_iterate_postExpectationOp`: Bellman operators, exact
  `Q`-value separation, minimum attainment, monotonicity, shift equivariance, and intertwining.
* `Papers.arxiv_2503_05276.IsFeasibleStationaryPolicy`,
  `Papers.arxiv_2503_05276.policyTransitionOp`,
  `Papers.arxiv_2503_05276.finiteHorizonExpectedCost`,
  `Papers.arxiv_2503_05276.IsAvgCostBellmanPair`,
  `Papers.arxiv_2503_05276.le_avgCost_of_isAvgCostBellmanPair`,
  `Papers.arxiv_2503_05276.exists_greedy_isFeasibleStationaryPolicy`,
  `Papers.arxiv_2503_05276.tendsto_avgCost_greedy_of_isAvgCostBellmanPair`: long-run average
  cost evaluation and average-cost Bellman optimality verification on the compact state space.
* `Papers.arxiv_2503_05276.viCustomerStep`, `Papers.arxiv_2503_05276.viAllCustomersSweep`,
  `Papers.arxiv_2503_05276.viSupplierStep`, `Papers.arxiv_2503_05276.viDecomposedSweep`,
  `Papers.arxiv_2503_05276.viDecomposedSweep_eq_postExpectationOp`,
  `Papers.arxiv_2503_05276.viBellmanUpdate_eq_preBellmanOp`: sequential location-by-location
  value-iteration sweep and exact equivalence with `postExpectationOp` and `preBellmanOp`.
* `Papers.arxiv_2503_05276.locationFeature`, `Papers.arxiv_2503_05276.maskedLocationFeature`,
  `Papers.arxiv_2503_05276.dirpFeatureVec`, `Papers.arxiv_2503_05276.dirpFlatFeatureVec`,
  `Papers.arxiv_2503_05276.linearVFA`, `Papers.arxiv_2503_05276.dirpVFA`,
  `Papers.arxiv_2503_05276.hasFDerivAt_linearVFA`,
  `Papers.arxiv_2503_05276.deriv_linearVFA_update`,
  `Papers.arxiv_2503_05276.exists_isLeast_crlActionMIP`,
  `Papers.arxiv_2503_05276.crlTDError`, `Papers.arxiv_2503_05276.crlStep`,
  `Papers.arxiv_2503_05276.eligTrace_iterate_eq_sum`: cubic-and-square-root basis features,
  exact weight gradient, MIQP attainment, and online temporal-difference eligibility traces.
* `Papers.arxiv_2503_05276.harmonicLearningRate`,
  `Papers.arxiv_2503_05276.not_summable_harmonicLearningRate`,
  `Papers.arxiv_2503_05276.summable_sq_harmonicLearningRate`,
  `Papers.arxiv_2503_05276.explorationRate`: Robbins--Monro harmonic step sizes and exploration.
* `Papers.arxiv_2503_05276.mem_feasibleActionSet_iff_abundant`,
  `Papers.arxiv_2503_05276.scarce_fleet_coupling_viBenchmarkInstance`,
  `Papers.arxiv_2503_05276.scarce_supply_coupling_viBenchmarkInstance`,
  `Papers.arxiv_2503_05276.isAvgCostBellmanPair_stochasticWitness`: abundant-resource decoupling,
  scarce-resource non-product coupling on `viBenchmarkInstance`, and a concrete Bellman witness.

## Source correspondence

* Section 3 (`\label{probdef}`, lines 277 & 299; `\label{longrun}`,
  lines 390–399) — `realizationVec`, `jointProb`, `isProbWeights_jointProb`, `preBellmanOp`,
  `finiteHorizonExpectedCost`, `IsAvgCostBellmanPair`, `le_avgCost_of_isAvgCostBellmanPair`,
  `tendsto_avgCost_greedy_of_isAvgCostBellmanPair`.
* Section 4 (`\label{CRL}`, Algorithm 1 `\label{RLalgo}`, lines 455–508) — `postExpectationOp`,
  `preMinOp`, `postBellmanOp`,
  `dirpQValue`, `dirpQValue_eq_actionCost_add_postExpectationOp`, `locationFeature`,
  `dirpFeatureVec`, `dirpFlatFeatureVec`, `linearVFA`, `dirpVFA`, `hasFDerivAt_linearVFA`,
  `exists_isLeast_crlActionMIP`, `crlTDError`, `crlStep`, `eligTrace_iterate_eq_sum`.
* Section 6.1 (`\label{sec:VI}`, Algorithm 3 `\label{VI}`, lines 661–685) — `viCustomerStep`,
  `viAllCustomersSweep`, `viSupplierStep`, `viDecomposedSweep`,
  `viDecomposedSweep_eq_postExpectationOp`, `viBellmanUpdate_eq_preBellmanOp`.
* Section 6.2 (`\label{sec:opt}`, lines 738–742) & Appendix A (`\label{sec:DRL}`,
  lines 1307–1309) — `mem_feasibleActionSet_iff_abundant`,
  `scarce_fleet_coupling_viBenchmarkInstance`, `scarce_supply_coupling_viBenchmarkInstance`.
* Section 6.4 (`\label{sec:sensitivity}`, lines 1006–1131), Section 6.5
  (`\label{sec:sensitivity_components}`, Table 3 `\label{tab:vfa_robustness}`, lines 1164–1195),
  & Appendix B (`\label{sec:instGen}`, line 1316) — `maskedLocationFeature`,
  `harmonicLearningRate`, `not_summable_harmonicLearningRate`,
  `summable_sq_harmonicLearningRate`, `explorationRate`, `baseExplorationDecay`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05276

/-! ### 1. Cross-Location Independent Realization Law -/

section RealizationLaw

variable {N : ℕ} {Φ : Fin (N + 1) → Type*}

/-- Realized supply-and-demand vector `(val 0 (ω 0), …, val N (ω N))` for realization `ω`. -/
def realizationVec (val : ∀ i : Fin (N + 1), Φ i → ℝ) (ω : ∀ i : Fin (N + 1), Φ i) :
    Fin (N + 1) → ℝ := fun i ↦ val i (ω i)
lemma realizationVec_def (val : ∀ i : Fin (N + 1), Φ i → ℝ) (ω : ∀ i : Fin (N + 1), Φ i) :
    realizationVec val ω = fun i ↦ val i (ω i) := rfl
@[simp, grind =] lemma realizationVec_apply (val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (ω : ∀ i : Fin (N + 1), Φ i) (i : Fin (N + 1)) : realizationVec val ω i = val i (ω i) := rfl
lemma nonneg_realizationVec {val : ∀ i : Fin (N + 1), Φ i → ℝ} (hval : ∀ i ωi, 0 ≤ val i ωi)
    (ω : ∀ i : Fin (N + 1), Φ i) (i : Fin (N + 1)) : 0 ≤ realizationVec val ω i := hval i (ω i)

/-- Product probability weight `∏ᵢ pᵢ(ωᵢ)` of a joint realization `ω` under independence. -/
def jointProb (p : ∀ i : Fin (N + 1), Φ i → ℝ) (ω : ∀ i : Fin (N + 1), Φ i) : ℝ :=
  ∏ i : Fin (N + 1), p i (ω i)
lemma jointProb_def (p : ∀ i : Fin (N + 1), Φ i → ℝ) (ω : ∀ i : Fin (N + 1), Φ i) :
    jointProb p ω = ∏ i : Fin (N + 1), p i (ω i) := rfl
@[simp, grind =] lemma jointProb_apply (p : ∀ i : Fin (N + 1), Φ i → ℝ)
    (ω : ∀ i : Fin (N + 1), Φ i) : jointProb p ω = ∏ i : Fin (N + 1), p i (ω i) := rfl
lemma jointProb_nonneg [∀ i, Fintype (Φ i)] {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) (ω : ∀ i : Fin (N + 1), Φ i) :
    0 ≤ jointProb p ω := Finset.prod_nonneg fun i _ ↦ (hp i).nonneg (ω i)

/-- The total mass of `jointProb p` factors as the product of the location marginal sums. -/
theorem sum_jointProb_eq_prod_sum [∀ i, Fintype (Φ i)] (p : ∀ i : Fin (N + 1), Φ i → ℝ) :
    ∑ ω : (∀ i : Fin (N + 1), Φ i), jointProb p ω = ∏ i : Fin (N + 1), ∑ φi : Φ i, p i φi :=
  (Fintype.prod_sum p).symm

/-- Cross-location product weights `jointProb p` form probability weights when each `p i` does. -/
theorem isProbWeights_jointProb [∀ i, Fintype (Φ i)] {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) : Optimization.IsProbWeights (jointProb p) := by
  rw [Optimization.isProbWeights_iff]
  refine ⟨jointProb_nonneg hp, ?_⟩
  rw [sum_jointProb_eq_prod_sum]; simp only [(hp _).sum_eq_one, Finset.prod_const_one]

end RealizationLaw

/-! ### 2. Pre-Decision, Post-Decision, and Q-Value Bellman Operators -/

section BellmanOperators

variable {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ i, Fintype (Φ i)]

/-- Post-decision expectation operator mapping `Vpre` to expected stochasticity cost plus
continuation value from post-decision state `s`. -/
noncomputable def postExpectationOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ)
    (s : Fin (N + 1) → ℝ) : ℝ :=
  ∑ ω : (∀ i : Fin (N + 1), Φ i), jointProb p ω *
    (stochCost inst s (realizationVec val ω) +
      Vpre (nextPreDecisionState inst s (realizationVec val ω)))
lemma postExpectationOp_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    postExpectationOp inst p val Vpre s = ∑ ω : (∀ i, Φ i), jointProb p ω *
      (stochCost inst s (realizationVec val ω) +
        Vpre (nextPreDecisionState inst s (realizationVec val ω))) := rfl

/-- Continuity of `postExpectationOp` whenever `Vpre` is continuous. -/
theorem continuous_postExpectationOp (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    {Vpre : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpre) :
    Continuous (postExpectationOp inst p val Vpre) := by
  refine continuous_finsetSum Finset.univ fun ω _ ↦ continuous_const.mul ?_
  have hpair : Continuous (fun s : Fin (N + 1) → ℝ ↦ (s, realizationVec val ω)) :=
    continuous_id.prodMk continuous_const
  exact ((continuous_stochCost inst).comp hpair).add
    (hV.comp ((continuous_nextPreDecisionState inst).comp hpair))

/-- Monotonicity of `postExpectationOp` under probability weights `p`. -/
theorem postExpectationOp_mono (inst : DIRPInstance N) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) (val : ∀ i : Fin (N + 1), Φ i → ℝ)
    {V₁ V₂ : (Fin (N + 1) → ℝ) → ℝ} (hle : ∀ x, V₁ x ≤ V₂ x) (s : Fin (N + 1) → ℝ) :
    postExpectationOp inst p val V₁ s ≤ postExpectationOp inst p val V₂ s :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
    (by linarith [hle (nextPreDecisionState inst s (realizationVec val ω))]) (jointProb_nonneg hp ω)

/-- State-space monotonicity of `postExpectationOp` when `V₁ ≤ V₂` holds on `stateSpace inst`. -/
theorem postExpectationOp_mono_on_stateSpace {inst : DIRPInstance N} (hw : IsWellPosedDIRP inst)
    {p : ∀ i : Fin (N + 1), Φ i → ℝ} (hp : ∀ i, Optimization.IsProbWeights (p i))
    {val : ∀ i : Fin (N + 1), Φ i → ℝ} (hval : ∀ i ωi, 0 ≤ val i ωi)
    {V₁ V₂ : (Fin (N + 1) → ℝ) → ℝ} (hle : ∀ x ∈ stateSpace inst, V₁ x ≤ V₂ x)
    {s : Fin (N + 1) → ℝ} (hs : s ∈ stateSpace inst) :
    postExpectationOp inst p val V₁ s ≤ postExpectationOp inst p val V₂ s :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
    (by linarith [hle _ (nextPreDecisionState_mem_stateSpace hw hs (nonneg_realizationVec hval ω))])
    (jointProb_nonneg hp ω)

/-- Constant-shift equivariance of `postExpectationOp` under probability weights `p`. -/
theorem postExpectationOp_add_const (inst : DIRPInstance N) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) (val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (c : ℝ) (s : Fin (N + 1) → ℝ) :
    postExpectationOp inst p val (fun x ↦ Vpre x + c) s =
      postExpectationOp inst p val Vpre s + c := by
  have hsum : ∑ ω : (∀ i : Fin (N + 1), Φ i), jointProb p ω * c = c := by
    rw [← Finset.sum_mul, (isProbWeights_jointProb hp).sum_eq_one, one_mul]
  conv_rhs => rw [← hsum]
  rw [postExpectationOp_def, postExpectationOp_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pre-decision minimization operator over `feasibleActionPairs inst x`. -/
noncomputable def preMinOp (inst : DIRPInstance N) (Vpost : (Fin (N + 1) → ℝ) → ℝ)
    (x : Fin (N + 1) → ℝ) : ℝ :=
  sInf ((fun ab : (Fin (N + 1) → ℝ) × (Fin N → ℕ) ↦
    actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1)) '' feasibleActionPairs inst x)
lemma preMinOp_def (inst : DIRPInstance N) (Vpost : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) :
    preMinOp inst Vpost x = sInf ((fun ab : (Fin (N + 1) → ℝ) × (Fin N → ℕ) ↦
      actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1)) ''
        feasibleActionPairs inst x) := rfl

private lemma continuous_actionCost_add_post (inst : DIRPInstance N) (x : Fin (N + 1) → ℝ)
    {Vpost : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpost) (b : Fin N → ℕ) :
    Continuous (fun a : Fin (N + 1) → ℝ ↦ actionCost inst a b + Vpost (postDecisionState x a)) :=
  (continuous_actionCost_left inst b).add
    (hV.comp (continuous_postDecisionState.comp (continuous_const.prodMk continuous_id)))

/-- Global minimum attainment of `preMinOp` on `feasibleActionPairs inst x` for `x ∈ stateSpace`. -/
theorem exists_isLeast_preMinOp {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) {Vpost : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpost) :
    ∃ ab ∈ feasibleActionPairs inst x,
      IsLeast ((fun p ↦ actionCost inst p.1 p.2 + Vpost (postDecisionState x p.1)) ''
        feasibleActionPairs inst x) (actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1)) ∧
      actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1) = preMinOp inst Vpost x := by
  obtain ⟨ab, hab, hLeast⟩ :=
    exists_isLeast_actionCost_add_on_feasibleActionPairs inst x (feasibleActionPairs_nonempty hx)
      Vpost hV
  exact ⟨ab, hab, hLeast, hLeast.csInf_eq.symm⟩

/-- Upper bound on `preMinOp inst Vpost x` from any feasible pair `(a, b)`. -/
theorem preMinOp_le_of_mem_feasibleActionPairs {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    {Vpost : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpost)
    {ab : (Fin (N + 1) → ℝ) × (Fin N → ℕ)} (hab : ab ∈ feasibleActionPairs inst x) :
    preMinOp inst Vpost x ≤ actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1) :=
  csInf_le (bddBelow_image_feasibleActionPairs inst x _ (continuous_actionCost_add_post inst x hV))
    ⟨ab, hab, rfl⟩

/-- Greatest-lower-bound characterization of `preMinOp` at `x ∈ stateSpace inst`. -/
theorem le_preMinOp_iff {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst)
    {Vpost : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpost) {c : ℝ} :
    c ≤ preMinOp inst Vpost x ↔ ∀ ab ∈ feasibleActionPairs inst x,
      c ≤ actionCost inst ab.1 ab.2 + Vpost (postDecisionState x ab.1) := by
  refine ⟨fun hc _ hab ↦ hc.trans (preMinOp_le_of_mem_feasibleActionPairs hV hab), fun hall ↦ ?_⟩
  apply le_csInf ((feasibleActionPairs_nonempty hx).image _)
  rintro _ ⟨ab, hab, rfl⟩; exact hall ab hab

/-- Monotonicity of `preMinOp` on `stateSpace inst` for continuous post-decision value functions. -/
theorem preMinOp_mono {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst)
    {V₁ V₂ : (Fin (N + 1) → ℝ) → ℝ} (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (hle : ∀ s ∈ stateSpace inst, V₁ s ≤ V₂ s) : preMinOp inst V₁ x ≤ preMinOp inst V₂ x := by
  rw [le_preMinOp_iff hx hV₂]; intro ab hab
  have hs := postDecisionState_mem_stateSpace hx ⟨ab.2, mem_feasibleActionPairs_iff.mp hab⟩
  exact (preMinOp_le_of_mem_feasibleActionPairs hV₁ hab).trans (by linarith [hle _ hs])

/-- Constant-shift equivariance of `preMinOp` at every `x ∈ stateSpace inst`. -/
theorem preMinOp_add_const {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) {Vpost : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpost) (c : ℝ) :
    preMinOp inst (fun s ↦ Vpost s + c) x = preMinOp inst Vpost x + c := by
  have hVc : Continuous (fun s ↦ Vpost s + c) := hV.add continuous_const
  obtain ⟨ab₁, hab₁, _, heq₁⟩ := exists_isLeast_preMinOp hx hV
  obtain ⟨ab₂, hab₂, _, heq₂⟩ := exists_isLeast_preMinOp hx hVc
  linarith [preMinOp_le_of_mem_feasibleActionPairs hVc hab₁,
    preMinOp_le_of_mem_feasibleActionPairs hV hab₂]

/-- Pre-decision Bellman operator `preMinOp inst (postExpectationOp inst p val Vpre)`. -/
noncomputable def preBellmanOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    (Fin (N + 1) → ℝ) → ℝ := preMinOp inst (postExpectationOp inst p val Vpre)
lemma preBellmanOp_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    preBellmanOp inst p val Vpre = preMinOp inst (postExpectationOp inst p val Vpre) := rfl
lemma preBellmanOp_apply (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) :
    preBellmanOp inst p val Vpre x = preMinOp inst (postExpectationOp inst p val Vpre) x := rfl

/-- Post-decision Bellman operator `postExpectationOp inst p val (preMinOp inst Vpost)`. -/
noncomputable def postBellmanOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpost : (Fin (N + 1) → ℝ) → ℝ) :
    (Fin (N + 1) → ℝ) → ℝ := postExpectationOp inst p val (preMinOp inst Vpost)
lemma postBellmanOp_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpost : (Fin (N + 1) → ℝ) → ℝ) :
    postBellmanOp inst p val Vpost = postExpectationOp inst p val (preMinOp inst Vpost) := rfl
lemma postBellmanOp_apply (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpost : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    postBellmanOp inst p val Vpost s = postExpectationOp inst p val (preMinOp inst Vpost) s := rfl

/-- State-action `Q`-value `Q(x, a, b)` from pre-decision state `x` and pair `(a, b)`. -/
noncomputable def dirpQValue (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (x a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) : ℝ :=
  actionCost inst a b + ∑ ω : (∀ i : Fin (N + 1), Φ i), jointProb p ω *
    (stochCost inst (postDecisionState x a) (realizationVec val ω) +
      Vpre (nextPreDecisionState inst (postDecisionState x a) (realizationVec val ω)))
lemma dirpQValue_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (x a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) :
    dirpQValue inst p val Vpre x a b = actionCost inst a b + ∑ ω : (∀ i, Φ i), jointProb p ω *
      (stochCost inst (postDecisionState x a) (realizationVec val ω) +
        Vpre (nextPreDecisionState inst (postDecisionState x a) (realizationVec val ω))) := rfl

/-- Exact `Q`-value separation identity `Q(x, a, b) = c_x(a, b) + V(s(x, a))`. -/
theorem dirpQValue_eq_actionCost_add_postExpectationOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ)
    (x a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) :
    dirpQValue inst p val Vpre x a b =
      actionCost inst a b + postExpectationOp inst p val Vpre (postDecisionState x a) := rfl

/-- `preBellmanOp` equals the infimum of `dirpQValue` over `feasibleActionPairs inst x`. -/
theorem preBellmanOp_eq_sInf_dirpQValue (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) :
    preBellmanOp inst p val Vpre x = sInf ((fun ab : (Fin (N + 1) → ℝ) × (Fin N → ℕ) ↦
      dirpQValue inst p val Vpre x ab.1 ab.2) '' feasibleActionPairs inst x) := rfl

/-- Constant-shift equivariance of `preBellmanOp` on `stateSpace inst`. -/
theorem preBellmanOp_add_const {inst : DIRPInstance N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ stateSpace inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) (val : ∀ i : Fin (N + 1), Φ i → ℝ)
    {Vpre : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpre) (c : ℝ) :
    preBellmanOp inst p val (fun y ↦ Vpre y + c) x = preBellmanOp inst p val Vpre x + c := by
  rw [preBellmanOp_apply, funext (postExpectationOp_add_const inst hp val Vpre c),
    preMinOp_add_const hx (continuous_postExpectationOp inst p val hV), ← preBellmanOp_apply]

/-- Exact intertwining of `postExpectationOp` with `preBellmanOp` and `postBellmanOp`. -/
theorem postExpectationOp_preBellmanOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    postExpectationOp inst p val (preBellmanOp inst p val Vpre) =
      postBellmanOp inst p val (postExpectationOp inst p val Vpre) := rfl

/-- Dual intertwining of `preMinOp` with `postBellmanOp` and `preBellmanOp`. -/
theorem preMinOp_postBellmanOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (Vpost : (Fin (N + 1) → ℝ) → ℝ) :
    preMinOp inst (postBellmanOp inst p val Vpost) =
      preBellmanOp inst p val (preMinOp inst Vpost) := rfl

/-- Multi-step iterate intertwining between `(postBellmanOp)^[k]` and `(preBellmanOp)^[k]`. -/
theorem postBellmanOp_iterate_postExpectationOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (k : ℕ) (V0 : (Fin (N + 1) → ℝ) → ℝ) :
    (postBellmanOp inst p val)^[k] (postExpectationOp inst p val V0) =
      postExpectationOp inst p val ((preBellmanOp inst p val)^[k] V0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      postExpectationOp_preBellmanOp]

/-- Dual multi-step iterate intertwining between `(preBellmanOp)^[k]` and `(postBellmanOp)^[k]`. -/
theorem preBellmanOp_iterate_preMinOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) (k : ℕ) (V0 : (Fin (N + 1) → ℝ) → ℝ) :
    (preBellmanOp inst p val)^[k] (preMinOp inst V0) =
      preMinOp inst ((postBellmanOp inst p val)^[k] V0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, preMinOp_postBellmanOp]

end BellmanOperators

/-! ### 3. Long-Run Average Cost and Average-Cost Bellman Optimality Verification -/

section AverageCostOptimality

variable {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ i, Fintype (Φ i)]

/-- Feasibility of a deterministic stationary policy `π` on `stateSpace inst`. -/
def IsFeasibleStationaryPolicy (inst : DIRPInstance N)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) : Prop :=
  ∀ x ∈ stateSpace inst, π x ∈ feasibleActionPairs inst x
lemma isFeasibleStationaryPolicy_def (inst : DIRPInstance N)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) :
    IsFeasibleStationaryPolicy inst π =
      (∀ x ∈ stateSpace inst, π x ∈ feasibleActionPairs inst x) := rfl
@[simp, grind =] lemma isFeasibleStationaryPolicy_iff {inst : DIRPInstance N}
    {π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)} :
    IsFeasibleStationaryPolicy inst π ↔
      ∀ x ∈ stateSpace inst, π x ∈ feasibleActionPairs inst x := Iff.rfl
theorem isFeasibleStationaryPolicy_zero (inst : DIRPInstance N) :
    IsFeasibleStationaryPolicy inst (fun _ ↦ (0, 0)) := fun _ hx ↦ zero_mem_feasibleActionPairs hx

/-- One-step expected cost incurred at state `x` under stationary policy `π`. -/
noncomputable def policyStageCost (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) (x : Fin (N + 1) → ℝ) : ℝ :=
  actionCost inst (π x).1 (π x).2 + ∑ ω : (∀ i, Φ i),
    jointProb p ω * stochCost inst (postDecisionState x (π x).1) (realizationVec val ω)
lemma policyStageCost_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) (x : Fin (N + 1) → ℝ) :
    policyStageCost inst p val π x = actionCost inst (π x).1 (π x).2 + ∑ ω : (∀ i, Φ i),
      jointProb p ω * stochCost inst (postDecisionState x (π x).1) (realizationVec val ω) := rfl

/-- Markov transition expectation operator `(P_π V)(x) = E_φ[V(x'(s(x, a_π), φ))]`. -/
noncomputable def policyTransitionOp (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ))
    (V : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) : ℝ :=
  ∑ ω : (∀ i, Φ i), jointProb p ω *
    V (nextPreDecisionState inst (postDecisionState x (π x).1) (realizationVec val ω))
lemma policyTransitionOp_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ))
    (V : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) :
    policyTransitionOp inst p val π V x = ∑ ω : (∀ i, Φ i), jointProb p ω *
      V (nextPreDecisionState inst (postDecisionState x (π x).1) (realizationVec val ω)) := rfl

lemma policyStageCost_add_policyTransitionOp (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ))
    (V : (Fin (N + 1) → ℝ) → ℝ) (x : Fin (N + 1) → ℝ) :
    policyStageCost inst p val π x + policyTransitionOp inst p val π V x =
      actionCost inst (π x).1 (π x).2 +
        postExpectationOp inst p val V (postDecisionState x (π x).1) := by
  rw [policyStageCost_def, policyTransitionOp_def, postExpectationOp_def, add_assoc,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Expected `K`-period cumulative cost starting from `x` under stationary policy `π`. -/
noncomputable def finiteHorizonExpectedCost (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) :
    ℕ → (Fin (N + 1) → ℝ) → ℝ
  | 0, _ => 0
  | K + 1, x => policyStageCost inst p val π x +
      policyTransitionOp inst p val π (finiteHorizonExpectedCost inst p val π K) x
@[simp, grind =] lemma finiteHorizonExpectedCost_zero (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) (x : Fin (N + 1) → ℝ) :
    finiteHorizonExpectedCost inst p val π 0 x = 0 := rfl
@[simp, grind =] lemma finiteHorizonExpectedCost_succ (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) (K : ℕ) (x : Fin (N + 1) → ℝ) :
    finiteHorizonExpectedCost inst p val π (K + 1) x = policyStageCost inst p val π x +
      policyTransitionOp inst p val π (finiteHorizonExpectedCost inst p val π K) x := rfl

/-- Explicit Markov-operator sum expansion `∑_{t=0}^{K-1} (P_π^t c_π)(x)`. -/
theorem finiteHorizonExpectedCost_eq_sum_iterate (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)) (K : ℕ) (x : Fin (N + 1) → ℝ) :
    finiteHorizonExpectedCost inst p val π K x = ∑ t ∈ Finset.range K,
      (policyTransitionOp inst p val π)^[t] (policyStageCost inst p val π) x := by
  induction K generalizing x with
  | zero => simp
  | succ K ih =>
    rw [finiteHorizonExpectedCost_succ, funext ih, policyTransitionOp_def]
    have hlin : (∑ ω : (∀ i, Φ i), jointProb p ω * ∑ t ∈ Finset.range K,
        (policyTransitionOp inst p val π)^[t] (policyStageCost inst p val π)
          (nextPreDecisionState inst (postDecisionState x (π x).1) (realizationVec val ω))) =
        ∑ t ∈ Finset.range K,
          (policyTransitionOp inst p val π)^[t + 1] (policyStageCost inst p val π) x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [Function.iterate_succ_apply', policyTransitionOp_def]
    rw [hlin, Finset.sum_range_succ' _ K, Function.iterate_zero_apply]; ring

/-- Average-cost Bellman optimality pair `(g, Vpre)` on `stateSpace inst`. -/
def IsAvgCostBellmanPair (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (g : ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) : Prop :=
  Continuous Vpre ∧ ∀ x ∈ stateSpace inst, g + Vpre x = preBellmanOp inst p val Vpre x
lemma isAvgCostBellmanPair_def (inst : DIRPInstance N) (p val : ∀ i : Fin (N + 1), Φ i → ℝ)
    (g : ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) : IsAvgCostBellmanPair inst p val g Vpre =
      (Continuous Vpre ∧ ∀ x ∈ stateSpace inst, g + Vpre x = preBellmanOp inst p val Vpre x) := rfl
@[simp, grind =] lemma isAvgCostBellmanPair_iff {inst : DIRPInstance N}
    {p val : ∀ i : Fin (N + 1), Φ i → ℝ} {g : ℝ} {Vpre : (Fin (N + 1) → ℝ) → ℝ} :
    IsAvgCostBellmanPair inst p val g Vpre ↔
      Continuous Vpre ∧ ∀ x ∈ stateSpace inst, g + Vpre x = preBellmanOp inst p val Vpre x :=
  Iff.rfl

/-- Existence of a deterministic Bellman-greedy feasible stationary policy for continuous `Vpre`. -/
theorem exists_greedy_isFeasibleStationaryPolicy (inst : DIRPInstance N)
    (p val : ∀ i : Fin (N + 1), Φ i → ℝ) {Vpre : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpre) :
    ∃ π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ),
      IsFeasibleStationaryPolicy inst π ∧ ∀ x ∈ stateSpace inst,
        actionCost inst (π x).1 (π x).2 +
          postExpectationOp inst p val Vpre (postDecisionState x (π x).1) =
            preBellmanOp inst p val Vpre x := by
  classical
  have hPost := continuous_postExpectationOp inst p val hV
  let π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ) := fun x ↦
    if hx : x ∈ stateSpace inst then (exists_isLeast_preMinOp hx hPost).choose else (0, 0)
  refine ⟨π, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show π x = _ from dite_eq_left hx]; exact (exists_isLeast_preMinOp hx hPost).choose_spec.1
  · rw [show π x = _ from dite_eq_left hx]
    exact (exists_isLeast_preMinOp hx hPost).choose_spec.2.2

/-- Exact `K`-period telescoping lower bound for any feasible stationary policy `π`. -/
theorem telescoping_le_finiteHorizonExpectedCost {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) {val : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hval : ∀ i ωi, 0 ≤ val i ωi) {g : ℝ} {Vpre : (Fin (N + 1) → ℝ) → ℝ}
    (hBellman : IsAvgCostBellmanPair inst p val g Vpre)
    {π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)}
    (hπ : IsFeasibleStationaryPolicy inst π) (K : ℕ) {x0 : Fin (N + 1) → ℝ}
    (hx0 : x0 ∈ stateSpace inst) :
    (K : ℝ) * g + Vpre x0 ≤ finiteHorizonExpectedCost inst p val π K x0 +
      (policyTransitionOp inst p val π)^[K] Vpre x0 := by
  induction K generalizing x0 with
  | zero => simp
  | succ K ih =>
    have hfeas := hπ x0 hx0
    have hone : g + Vpre x0 ≤
        policyStageCost inst p val π x0 + policyTransitionOp inst p val π Vpre x0 := by
      rw [policyStageCost_add_policyTransitionOp, hBellman.2 x0 hx0, preBellmanOp_apply]
      exact preMinOp_le_of_mem_feasibleActionPairs
        (continuous_postExpectationOp inst p val hBellman.1) hfeas
    have hkg : (K : ℝ) * g = ∑ ω : (∀ i, Φ i), jointProb p ω * ((K : ℝ) * g) := by
      rw [← Finset.sum_mul, (isProbWeights_jointProb hp).sum_eq_one, one_mul]
    have hstep : (K : ℝ) * g + policyTransitionOp inst p val π Vpre x0 ≤
        policyTransitionOp inst p val π (finiteHorizonExpectedCost inst p val π K) x0 +
          (policyTransitionOp inst p val π)^[K + 1] Vpre x0 := by
      rw [hkg, Function.iterate_succ_apply', policyTransitionOp_def, policyTransitionOp_def,
        policyTransitionOp_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hx' := stageTransition_mem_stateSpace hw hx0 ⟨(π x0).2, mem_feasibleActionPairs_iff.mp
        hfeas⟩ (nonneg_realizationVec hval ω)
      linarith [mul_le_mul_of_nonneg_left (ih hx') (jointProb_nonneg hp ω)]
    push_cast; rw [finiteHorizonExpectedCost_succ]; linarith

/-- Exact `K`-period telescoping identity for a Bellman-greedy stationary policy `π`. -/
theorem telescoping_eq_finiteHorizonExpectedCost_of_greedy {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) {val : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hval : ∀ i ωi, 0 ≤ val i ωi) {g : ℝ} {Vpre : (Fin (N + 1) → ℝ) → ℝ}
    (hBellman : IsAvgCostBellmanPair inst p val g Vpre)
    {π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)}
    (hπ : IsFeasibleStationaryPolicy inst π)
    (hgreedy : ∀ x ∈ stateSpace inst, actionCost inst (π x).1 (π x).2 +
      postExpectationOp inst p val Vpre (postDecisionState x (π x).1) =
        preBellmanOp inst p val Vpre x)
    (K : ℕ) {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst) :
    (K : ℝ) * g + Vpre x0 = finiteHorizonExpectedCost inst p val π K x0 +
      (policyTransitionOp inst p val π)^[K] Vpre x0 := by
  induction K generalizing x0 with
  | zero => simp
  | succ K ih =>
    have hfeas := hπ x0 hx0
    have hone : g + Vpre x0 =
        policyStageCost inst p val π x0 + policyTransitionOp inst p val π Vpre x0 := by
      rw [policyStageCost_add_policyTransitionOp, hgreedy x0 hx0, hBellman.2 x0 hx0]
    have hkg : (K : ℝ) * g = ∑ ω : (∀ i, Φ i), jointProb p ω * ((K : ℝ) * g) := by
      rw [← Finset.sum_mul, (isProbWeights_jointProb hp).sum_eq_one, one_mul]
    have hstep : (K : ℝ) * g + policyTransitionOp inst p val π Vpre x0 =
        policyTransitionOp inst p val π (finiteHorizonExpectedCost inst p val π K) x0 +
          (policyTransitionOp inst p val π)^[K + 1] Vpre x0 := by
      rw [hkg, Function.iterate_succ_apply', policyTransitionOp_def, policyTransitionOp_def,
        policyTransitionOp_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hx' := stageTransition_mem_stateSpace hw hx0 ⟨(π x0).2, mem_feasibleActionPairs_iff.mp
        hfeas⟩ (nonneg_realizationVec hval ω)
      linear_combination jointProb p ω * ih hx'
    push_cast; rw [finiteHorizonExpectedCost_succ]; linarith

private lemma exists_uniform_span_bound_on_stateSpace {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) {val : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hval : ∀ i ωi, 0 ≤ val i ωi) {Vpre : (Fin (N + 1) → ℝ) → ℝ} (hV : Continuous Vpre) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)),
      IsFeasibleStationaryPolicy inst π → ∀ x0 ∈ stateSpace inst, ∀ K : ℕ,
        |Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0| ≤ M := by
  obtain ⟨xMin, hxMin, hMin⟩ :=
    (isCompact_stateSpace inst).exists_isMinOn hw.stateSpace_nonempty hV.continuousOn
  obtain ⟨xMax, hxMax, hMax⟩ :=
    (isCompact_stateSpace inst).exists_isMaxOn hw.stateSpace_nonempty hV.continuousOn
  have hlo : ∀ y ∈ stateSpace inst, Vpre xMin ≤ Vpre y := fun y hy ↦ isMinOn_iff.mp hMin y hy
  have hhi : ∀ y ∈ stateSpace inst, Vpre y ≤ Vpre xMax := fun y hy ↦ isMaxOn_iff.mp hMax y hy
  have hbnd : ∀ (π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)),
      IsFeasibleStationaryPolicy inst π → ∀ K : ℕ, ∀ x ∈ stateSpace inst,
        Vpre xMin ≤ (policyTransitionOp inst p val π)^[K] Vpre x ∧
          (policyTransitionOp inst p val π)^[K] Vpre x ≤ Vpre xMax := by
    intro π hπ K
    induction K with
    | zero => exact fun x hx ↦ ⟨hlo x hx, hhi x hx⟩
    | succ K ih =>
      intro x hx
      have hprob := (isProbWeights_jointProb hp).sum_eq_one
      rw [Function.iterate_succ_apply', policyTransitionOp_def]
      have hmem : ∀ ω, nextPreDecisionState inst (postDecisionState x (π x).1)
          (realizationVec val ω) ∈ stateSpace inst := fun ω ↦
        stageTransition_mem_stateSpace hw hx ⟨(π x).2, mem_feasibleActionPairs_iff.mp (hπ x hx)⟩
          (nonneg_realizationVec hval ω)
      refine ⟨?_, ?_⟩
      · calc
          Vpre xMin = ∑ ω : (∀ i, Φ i), jointProb p ω * Vpre xMin := by
            rw [← Finset.sum_mul, hprob, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (ih _ (hmem ω)).1 (jointProb_nonneg hp ω)
      · calc
          _ ≤ ∑ ω : (∀ i, Φ i), jointProb p ω * Vpre xMax := Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (ih _ (hmem ω)).2 (jointProb_nonneg hp ω)
          _ = Vpre xMax := by rw [← Finset.sum_mul, hprob, one_mul]
  refine ⟨Vpre xMax - Vpre xMin, sub_nonneg.mpr (hlo xMax hxMax), fun π hπ x0 hx0 K ↦ ?_⟩
  obtain ⟨hb₁, hb₂⟩ := hbnd π hπ K x0 hx0
  exact abs_le.mpr ⟨by linarith [hlo x0 hx0], by linarith [hhi x0 hx0]⟩

/-- Average-cost Bellman lower-bound verification for any feasible stationary policy `π`. -/
theorem le_avgCost_of_isAvgCostBellmanPair {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) {val : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hval : ∀ i ωi, 0 ≤ val i ωi) {g : ℝ} {Vpre : (Fin (N + 1) → ℝ) → ℝ}
    (hBellman : IsAvgCostBellmanPair inst p val g Vpre)
    {π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)}
    (hπ : IsFeasibleStationaryPolicy inst π) {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst) :
    (∀ K : ℕ, 0 < K →
      g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) ≤
        finiteHorizonExpectedCost inst p val π K x0 / (K : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in Filter.atTop,
      g - ε ≤ finiteHorizonExpectedCost inst p val π K x0 / (K : ℝ) := by
  have hdiv : ∀ K : ℕ, 0 < K →
      g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) ≤
        finiteHorizonExpectedCost inst p val π K x0 / (K : ℝ) := by
    intro K hK; have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have htel := telescoping_le_finiteHorizonExpectedCost hw hp hval hBellman hπ K hx0
    rw [le_div_iff₀ hKR]
    have hid : (g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ)) * (K : ℝ) =
        (K : ℝ) * g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) := by
      field_simp [hKR.ne']
    linarith
  refine ⟨hdiv, fun ε hε ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := exists_uniform_span_bound_on_stateSpace hw hp hval hBellman.1
  have htend : Filter.Tendsto (fun K : ℕ ↦ M / (K : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually (gt_mem_nhds hε), Filter.eventually_gt_atTop 0] with K hMK hK
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hquot : -(M / (K : ℝ)) ≤
      (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp (hM π hπ x0 hx0 K)).1 hKR.le
  linarith [hdiv K hK]

/-- Average-cost Bellman optimality convergence: for any Bellman-greedy feasible stationary policy
`π` and `x0 ∈ stateSpace inst`, the `K`-period average cost converges to `g` as `K → ∞`. -/
theorem tendsto_avgCost_greedy_of_isAvgCostBellmanPair {inst : DIRPInstance N}
    (hw : IsWellPosedDIRP inst) {p : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hp : ∀ i, Optimization.IsProbWeights (p i)) {val : ∀ i : Fin (N + 1), Φ i → ℝ}
    (hval : ∀ i ωi, 0 ≤ val i ωi) {g : ℝ} {Vpre : (Fin (N + 1) → ℝ) → ℝ}
    (hBellman : IsAvgCostBellmanPair inst p val g Vpre)
    {π : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) × (Fin N → ℕ)}
    (hπ : IsFeasibleStationaryPolicy inst π)
    (hgreedy : ∀ x ∈ stateSpace inst, actionCost inst (π x).1 (π x).2 +
      postExpectationOp inst p val Vpre (postDecisionState x (π x).1) =
        preBellmanOp inst p val Vpre x)
    {x0 : Fin (N + 1) → ℝ} (hx0 : x0 ∈ stateSpace inst) :
    Filter.Tendsto (fun K : ℕ ↦ finiteHorizonExpectedCost inst p val π K x0 / (K : ℝ))
      Filter.atTop (nhds g) := by
  obtain ⟨M, _, hM⟩ := exists_uniform_span_bound_on_stateSpace hw hp hval hBellman.1
  have htendM : Filter.Tendsto (fun K : ℕ ↦ M / (K : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlo : Filter.Tendsto (fun K : ℕ ↦ g - M / (K : ℝ)) Filter.atTop (nhds g) := by
    simpa using (tendsto_const_nhds (x := g)).sub htendM
  have hhi : Filter.Tendsto (fun K : ℕ ↦ g + M / (K : ℝ)) Filter.atTop (nhds g) := by
    simpa using (tendsto_const_nhds (x := g)).add htendM
  have hratio : ∀ K : ℕ, 0 < K → finiteHorizonExpectedCost inst p val π K x0 / (K : ℝ) =
      g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) := by
    intro K hK; have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have htel := telescoping_eq_finiteHorizonExpectedCost_of_greedy hw hp hval hBellman hπ hgreedy
      K hx0
    rw [div_eq_iff hKR.ne']
    have hid : (g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ)) * (K : ℝ) =
        (K : ℝ) * g + (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) := by
      field_simp [hKR.ne']
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hquot : -(M / (K : ℝ)) ≤
        (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp (hM π hπ x0 hx0 K)).1 hKR.le
    linarith [hratio K hK]
  · filter_upwards [Filter.eventually_gt_atTop 0] with K hK
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hquot : (Vpre x0 - (policyTransitionOp inst p val π)^[K] Vpre x0) / (K : ℝ) ≤
        M / (K : ℝ) := div_le_div_of_nonneg_right (abs_le.mp (hM π hπ x0 hx0 K)).2 hKR.le
    linarith [hratio K hK]

end AverageCostOptimality

/-! ### 4. Exact Decomposed Value Iteration Sweep -/

section DecomposedValueIteration

/-- One-dimensional customer realization sweep step updating location `i.succ`. -/
noncomputable def viCustomerStep {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (i : Fin N) (pi vali : Φ i.succ → ℝ)
    (Vnext : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) : ℝ :=
  ∑ φi : Φ i.succ, pi φi * (custStochCost inst (s i.succ) (vali φi) +
    Vnext (Function.update s i.succ (posPart (s i.succ - vali φi))))
lemma viCustomerStep_def {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (i : Fin N) (pi vali : Φ i.succ → ℝ)
    (Vnext : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    viCustomerStep inst i pi vali Vnext s = ∑ φi : Φ i.succ, pi φi *
      (custStochCost inst (s i.succ) (vali φi) +
        Vnext (Function.update s i.succ (posPart (s i.succ - vali φi)))) := rfl

/-- Backward sweep across all customer locations `N, N - 1, …, 1` via `Fin.foldr`. -/
noncomputable def viAllCustomersSweep {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) : (Fin (N + 1) → ℝ) → ℝ :=
  Fin.foldr N (fun i V ↦ viCustomerStep inst i (p i.succ) (val i.succ) V) Vpre
lemma viAllCustomersSweep_def {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    viAllCustomersSweep inst p val Vpre =
      Fin.foldr N (fun i V ↦ viCustomerStep inst i (p i.succ) (val i.succ) V) Vpre := rfl

/-- One-dimensional supplier realization sweep step updating location `0`. -/
noncomputable def viSupplierStep {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p0 val0 : Φ 0 → ℝ)
    (V1 : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) : ℝ :=
  ∑ φ0 : Φ 0, p0 φ0 * (supplierStochCost inst (s 0) (val0 φ0) +
    V1 (Function.update s 0 (min (s 0 + val0 φ0) (inst.cap 0))))
lemma viSupplierStep_def {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p0 val0 : Φ 0 → ℝ)
    (V1 : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    viSupplierStep inst p0 val0 V1 s = ∑ φ0 : Φ 0, p0 φ0 *
      (supplierStochCost inst (s 0) (val0 φ0) +
        V1 (Function.update s 0 (min (s 0 + val0 φ0) (inst.cap 0)))) := rfl

/-- Full decomposed post-decision sweep applying `viAllCustomersSweep` then `viSupplierStep`. -/
noncomputable def viDecomposedSweep {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) : (Fin (N + 1) → ℝ) → ℝ :=
  viSupplierStep inst (p 0) (val 0) (viAllCustomersSweep inst p val Vpre)
lemma viDecomposedSweep_def {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    viDecomposedSweep inst p val Vpre =
      viSupplierStep inst (p 0) (val 0) (viAllCustomersSweep inst p val Vpre) := rfl

/-- Decomposed Bellman update `preMinOp inst (viDecomposedSweep inst p val Vpre)`. -/
noncomputable def viBellmanUpdate {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) : (Fin (N + 1) → ℝ) → ℝ :=
  preMinOp inst (viDecomposedSweep inst p val Vpre)
lemma viBellmanUpdate_def {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) (p val : ∀ j : Fin (N + 1), Φ j → ℝ) (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    viBellmanUpdate inst p val Vpre = preMinOp inst (viDecomposedSweep inst p val Vpre) := rfl

private lemma sum_pi_fin_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin (n + 1), α i) → ℝ) : ∑ ω : (∀ i : Fin (n + 1), α i), f ω =
      ∑ a0 : α 0, ∑ ω' : (∀ i : Fin n, α i.succ), f (Fin.cons a0 ω') := by
  rw [← (Fin.consEquiv α).sum_comp, Fintype.sum_prod_type]; rfl

private lemma update_cons_succ {n : ℕ} (s0 : ℝ) (t : Fin n → ℝ) (j : Fin n) (u : ℝ) :
    Function.update (Fin.cons s0 t : Fin (n + 1) → ℝ) j.succ u =
      Fin.cons s0 (Function.update t j u) := by
  ext k; refine Fin.cases ?_ (fun m ↦ ?_) k
  · change Function.update (Fin.cons s0 t : Fin (n + 1) → ℝ) j.succ u 0 = s0
    exact Function.update_of_ne (Fin.succ_ne_zero j).symm u (Fin.cons s0 t : Fin (n + 1) → ℝ)
  · by_cases h : m = j
    · subst h; simp
    · simp [show m.succ ≠ j.succ from fun heq ↦ h (Fin.succ_inj.mp heq), h]

private lemma foldr_customer_cons {N : ℕ} {Φ : Fin (N + 2) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance (N + 1)) (inst' : DIRPInstance N)
    (hc : inst'.custHoldCost = inst.custHoldCost)
    (hl : inst'.lostSalePenalty = inst.lostSalePenalty)
    (p val : ∀ j : Fin (N + 2), Φ j → ℝ) (Vpre : (Fin (N + 2) → ℝ) → ℝ) (s0 : ℝ)
    (t : Fin (N + 1) → ℝ) :
    (Fin.foldr N (fun i V ↦ viCustomerStep inst i.succ (p i.succ.succ) (val i.succ.succ) V) Vpre)
      (Fin.cons s0 t) =
    viAllCustomersSweep (Φ := fun j ↦ Φ j.succ) inst' (fun j ↦ p j.succ) (fun j ↦ val j.succ)
      (fun t' ↦ Vpre (Fin.cons s0 t')) t := by
  have hcost : ∀ si φi, custStochCost inst' si φi = custStochCost inst si φi := fun si φi ↦ by
    rw [custStochCost_def, custStochCost_def, hc, hl]
  rw [viAllCustomersSweep_def]
  suffices hinner : ∀ (k : ℕ) (idx : Fin k → Fin N) (u : Fin (N + 1) → ℝ),
      (Fin.foldr k (fun r W ↦
        viCustomerStep inst (idx r).succ (p (idx r).succ.succ) (val (idx r).succ.succ) W) Vpre)
          (Fin.cons s0 u) =
      (Fin.foldr k (fun r W ↦ viCustomerStep (Φ := fun j ↦ Φ j.succ) inst' (idx r)
        (p (idx r).succ.succ) (val (idx r).succ.succ) W)
          (fun u' ↦ Vpre (Fin.cons s0 u'))) u from hinner N id t
  intro k; induction k with
  | zero => intros; rfl
  | succ k ihk =>
    intro idx u; rw [Fin.foldr_succ, Fin.foldr_succ, viCustomerStep_def, viCustomerStep_def]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fin.cons_succ, hcost, update_cons_succ, ihk (fun r ↦ idx r.succ)]

/-- Exact multi-customer expectation expansion of `viAllCustomersSweep` under `p`. -/
theorem viAllCustomersSweep_eq_sum {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) {p : ∀ j : Fin (N + 1), Φ j → ℝ}
    (hp : ∀ j, Optimization.IsProbWeights (p j)) (val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    viAllCustomersSweep inst p val Vpre s = ∑ ωc : (∀ i : Fin N, Φ i.succ),
      (∏ i : Fin N, p i.succ (ωc i)) *
        ((∑ i : Fin N, custStochCost inst (s i.succ) (val i.succ (ωc i))) +
          Vpre (Fin.cons (s 0) (fun i : Fin N ↦ posPart (s i.succ - val i.succ (ωc i))))) := by
  induction N with
  | zero =>
    rw [viAllCustomersSweep_def]; change Vpre s = _
    have huniq : Unique (∀ i : Fin 0, Φ i.succ) := inferInstance
    rw [Fintype.sum_unique]; simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, one_mul, zero_add]
    exact congrArg Vpre (funext fun j ↦ Fin.cases rfl (fun i ↦ i.elim0) j)
  | succ N ih =>
    let inst' : DIRPInstance N :=
      ⟨fun j ↦ inst.cap j.succ, inst.vehicleCap, inst.fleetSize, inst.fixedVehicleCost,
        inst.distCostRate, fun i ↦ inst.dist i.succ, inst.salePrice, inst.supplierHoldCost,
        inst.custHoldCost, inst.lostSalePenalty⟩
    have hcost : ∀ si φi, custStochCost inst' si φi = custStochCost inst si φi := fun si φi ↦ by
      rw [custStochCost_def, custStochCost_def]
    rw [viAllCustomersSweep_def, Fin.foldr_succ, viCustomerStep_def, sum_pi_fin_succ]
    refine Finset.sum_congr rfl fun φ1 _ ↦ ?_
    let sUpd : Fin (N + 2) → ℝ := Function.update s (0 : Fin (N + 1)).succ
      (posPart (s (0 : Fin (N + 1)).succ - val (0 : Fin (N + 1)).succ φ1))
    have hsUpd : sUpd = Fin.cons (s 0) (Fin.tail sUpd) := (Fin.cons_self_tail sUpd).symm
    have hfold := foldr_customer_cons inst inst' rfl rfl p val Vpre (s 0) (Fin.tail sUpd)
    change p (0 : Fin (N + 1)).succ φ1 *
      (custStochCost inst (s (0 : Fin (N + 1)).succ) (val (0 : Fin (N + 1)).succ φ1) +
        (Fin.foldr N (fun i V ↦ viCustomerStep inst i.succ (p i.succ.succ) (val i.succ.succ) V)
          Vpre) sUpd) = _
    rw [hsUpd, hfold, ih (Φ := fun j ↦ Φ j.succ) inst' (fun j ↦ hp j.succ) (fun j ↦ val j.succ)
      (fun t' ↦ Vpre (Fin.cons (s 0) t')) (Fin.tail sUpd)]
    have hprodOne : ∑ ω' : (∀ i : Fin N, Φ i.succ.succ), (∏ i : Fin N, p i.succ.succ (ω' i)) = 1 :=
      by rw [← Fintype.prod_sum]; simp only [(hp _).sum_eq_one, Finset.prod_const_one]
    have htail0 : Fin.tail sUpd 0 =
        posPart (s (0 : Fin (N + 1)).succ - val (0 : Fin (N + 1)).succ φ1) := by
      simp [sUpd, Fin.tail]
    have htailSucc : ∀ i : Fin N, Fin.tail sUpd i.succ = s i.succ.succ := fun i ↦
      Function.update_of_ne (fun heq ↦ Fin.succ_ne_zero i (Fin.succ_inj.mp heq)) _ s
    have hconst : custStochCost inst (s (0 : Fin (N + 1)).succ) (val (0 : Fin (N + 1)).succ φ1) =
        ∑ ω' : (∀ i : Fin N, Φ i.succ.succ), (∏ i : Fin N, p i.succ.succ (ω' i)) *
          custStochCost inst (s (0 : Fin (N + 1)).succ) (val (0 : Fin (N + 1)).succ φ1) := by
      rw [← Finset.sum_mul, hprodOne, one_mul]
    rw [hconst, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    have hconsEq : Fin.cons (Fin.tail sUpd 0)
        (fun i : Fin N ↦ posPart (Fin.tail sUpd i.succ - val i.succ.succ (ω' i))) =
        fun i : Fin (N + 1) ↦ posPart (s i.succ -
          val i.succ (Fin.cons (α := fun i : Fin (N + 1) ↦ Φ i.succ) φ1 ω' i)) := by
      ext k; refine Fin.cases (by simp [htail0]) (fun i ↦ by simp [htailSucc i]) k
    rw [hconsEq, Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hcost, htailSucc]; ring

/-- Exact Value-Iteration Decomposition Theorem: under cross-location independent probability
weights `p`, `viDecomposedSweep` equals `postExpectationOp` identically at every state `s`. -/
theorem viDecomposedSweep_eq_postExpectationOp {N : ℕ} {Φ : Fin (N + 1) → Type*}
    [∀ j, Fintype (Φ j)] (inst : DIRPInstance N) {p : ∀ j : Fin (N + 1), Φ j → ℝ}
    (hp : ∀ j, Optimization.IsProbWeights (p j)) (val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) (s : Fin (N + 1) → ℝ) :
    viDecomposedSweep inst p val Vpre s = postExpectationOp inst p val Vpre s := by
  rw [viDecomposedSweep_def, viSupplierStep_def, postExpectationOp_def, sum_pi_fin_succ]
  have hprodOne : ∑ ωc : (∀ i : Fin N, Φ i.succ), (∏ i : Fin N, p i.succ (ωc i)) = 1 := by
    rw [← Fintype.prod_sum]; simp only [(hp _).sum_eq_one, Finset.prod_const_one]
  refine Finset.sum_congr rfl fun φ0 _ ↦ ?_
  let s0Upd : Fin (N + 1) → ℝ := Function.update s 0 (min (s 0 + val 0 φ0) (inst.cap 0))
  rw [viAllCustomersSweep_eq_sum inst hp val Vpre s0Upd]
  have hconst : supplierStochCost inst (s 0) (val 0 φ0) = ∑ ωc : (∀ i : Fin N, Φ i.succ),
      (∏ i : Fin N, p i.succ (ωc i)) * supplierStochCost inst (s 0) (val 0 φ0) := by
    rw [← Finset.sum_mul, hprodOne, one_mul]
  rw [hconst, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ωc _ ↦ ?_
  have hs0 : s0Upd 0 = min (s 0 + val 0 φ0) (inst.cap 0) := by simp [s0Upd]
  have hsSucc : ∀ i : Fin N, s0Upd i.succ = s i.succ := fun i ↦ by simp [s0Upd, Fin.succ_ne_zero]
  have hstate : Fin.cons (s0Upd 0)
      (fun i : Fin N ↦ posPart (s0Upd i.succ - val i.succ (ωc i))) =
      nextPreDecisionState inst s (realizationVec val (Fin.cons φ0 ωc)) := by
    ext j; refine Fin.cases (by simp [hs0]) (fun i ↦ by simp [hsSucc i]) j
  have hstoch : supplierStochCost inst (s 0) (val 0 φ0) +
      (∑ i : Fin N, custStochCost inst (s0Upd i.succ) (val i.succ (ωc i))) =
      stochCost inst s (realizationVec val (Fin.cons φ0 ωc)) := by rw [stochCost_def]; simp [hsSucc]
  have hprob : p 0 φ0 * (∏ i : Fin N, p i.succ (ωc i)) = jointProb p (Fin.cons φ0 ωc) := by
    rw [jointProb_def, Fin.prod_univ_succ]; simp
  rw [hstate, ← hprob, ← hstoch]; ring

/-- `viBellmanUpdate` coincides identically with `preBellmanOp` under independent weights `p`. -/
theorem viBellmanUpdate_eq_preBellmanOp {N : ℕ} {Φ : Fin (N + 1) → Type*} [∀ j, Fintype (Φ j)]
    (inst : DIRPInstance N) {p : ∀ j : Fin (N + 1), Φ j → ℝ}
    (hp : ∀ j, Optimization.IsProbWeights (p j)) (val : ∀ j : Fin (N + 1), Φ j → ℝ)
    (Vpre : (Fin (N + 1) → ℝ) → ℝ) :
    viBellmanUpdate inst p val Vpre = preBellmanOp inst p val Vpre := by
  rw [viBellmanUpdate_def, preBellmanOp_def]
  exact congrArg (preMinOp inst) (funext (viDecomposedSweep_eq_postExpectationOp inst hp val Vpre))

end DecomposedValueIteration

/-! ### 5. CRL Nonlinear Basis VFA, Gradient, MIQP Attainment, and TD(λ) Dynamics -/

section ConstrainedRL

/-- Four per-location inventory basis features `(u, u², u³, √u)` indexed by `m : Fin 4`. -/
noncomputable def locationFeature (m : Fin 4) (u : ℝ) : ℝ :=
  match m with | 0 => u | 1 => u ^ 2 | 2 => u ^ 3 | 3 => Real.sqrt u
@[simp, grind =] lemma locationFeature_zero (u : ℝ) : locationFeature 0 u = u := rfl
@[simp, grind =] lemma locationFeature_one (u : ℝ) : locationFeature 1 u = u ^ 2 := rfl
@[simp, grind =] lemma locationFeature_two (u : ℝ) : locationFeature 2 u = u ^ 3 := rfl
@[simp, grind =] lemma locationFeature_three (u : ℝ) : locationFeature 3 u = Real.sqrt u := rfl
@[simp, grind =] lemma locationFeature_eval_zero (m : Fin 4) : locationFeature m 0 = 0 := by
  fin_cases m <;> simp [locationFeature]
lemma sq_locationFeature_three_of_nonneg {u : ℝ} (hu : 0 ≤ u) : (locationFeature 3 u) ^ 2 = u :=
  Real.sq_sqrt hu

/-- Continuity of each per-location inventory basis function `u ↦ locationFeature m u`. -/
theorem continuous_locationFeature (m : Fin 4) : Continuous (locationFeature m) := by
  fin_cases m
  · exact continuous_id
  · exact continuous_pow 2
  · exact continuous_pow 3
  · exact Real.continuous_sqrt

/-- Selectively masked per-location basis feature controlled by `mask : Fin 4 → Bool`. -/
noncomputable def maskedLocationFeature (mask : Fin 4 → Bool) (m : Fin 4) (u : ℝ) : ℝ :=
  if mask m then locationFeature m u else 0
lemma maskedLocationFeature_def (mask : Fin 4 → Bool) (m : Fin 4) (u : ℝ) :
    maskedLocationFeature mask m u = if mask m then locationFeature m u else 0 := rfl
@[simp, grind =] lemma maskedLocationFeature_all_true (m : Fin 4) (u : ℝ) :
    maskedLocationFeature (fun _ ↦ true) m u = locationFeature m u := rfl
@[simp, grind =] lemma maskedLocationFeature_all_false (m : Fin 4) (u : ℝ) :
    maskedLocationFeature (fun _ ↦ false) m u = 0 := rfl
theorem continuous_maskedLocationFeature (mask : Fin 4 → Bool) (m : Fin 4) :
    Continuous (maskedLocationFeature mask m) := by
  unfold maskedLocationFeature
  by_cases h : mask m <;> simp [h, continuous_locationFeature, continuous_const]

/-- Unflattened `(N + 1) × 4` post-decision feature map `(i, m) ↦ locationFeature m (s i)`. -/
noncomputable def dirpFeatureVec {N : ℕ} (s : Fin (N + 1) → ℝ) : Fin (N + 1) × Fin 4 → ℝ :=
  fun p ↦ locationFeature p.2 (s p.1)
lemma dirpFeatureVec_def {N : ℕ} (s : Fin (N + 1) → ℝ) :
    dirpFeatureVec s = fun p : Fin (N + 1) × Fin 4 ↦ locationFeature p.2 (s p.1) := rfl
@[simp, grind =] lemma dirpFeatureVec_apply {N : ℕ} (s : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) (m : Fin 4) : dirpFeatureVec s (i, m) = locationFeature m (s i) := rfl

/-- Flattened `4 * (N + 1)`-dimensional post-decision feature vector `ψ(s)`. -/
noncomputable def dirpFlatFeatureVec {N : ℕ} (s : Fin (N + 1) → ℝ) : Fin (4 * (N + 1)) → ℝ :=
  fun k ↦ locationFeature (finProdFinEquiv.symm k).1 (s (finProdFinEquiv.symm k).2)
lemma dirpFlatFeatureVec_def {N : ℕ} (s : Fin (N + 1) → ℝ) (k : Fin (4 * (N + 1))) :
    dirpFlatFeatureVec s k =
      locationFeature (finProdFinEquiv.symm k).1 (s (finProdFinEquiv.symm k).2) := rfl
@[simp, grind =] lemma dirpFlatFeatureVec_finProdFinEquiv {N : ℕ} (s : Fin (N + 1) → ℝ)
    (m : Fin 4) (i : Fin (N + 1)) :
    dirpFlatFeatureVec s (finProdFinEquiv (m, i)) = locationFeature m (s i) := by
  simp [dirpFlatFeatureVec]

theorem continuous_dirpFeatureVec {N : ℕ} : Continuous (dirpFeatureVec (N := N)) :=
  continuous_pi fun p ↦ (continuous_locationFeature p.2).comp (continuous_apply p.1)
theorem continuous_dirpFlatFeatureVec {N : ℕ} : Continuous (dirpFlatFeatureVec (N := N)) :=
  continuous_pi fun k ↦ (continuous_locationFeature (finProdFinEquiv.symm k).1).comp
    (continuous_apply (finProdFinEquiv.symm k).2)

/-- Linearly parameterized post-decision VFA `v̂_w(s) = ∑ k, w k * ψ s k`. -/
def linearVFA {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (w : Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) : ℝ := ∑ k : Fin d, w k * ψ s k
lemma linearVFA_def {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (w : Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) : linearVFA ψ w s = ∑ k : Fin d, w k * ψ s k := rfl
@[simp, grind =] lemma linearVFA_zero_weights {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) : linearVFA ψ 0 s = 0 := by simp [linearVFA]
lemma linearVFA_add_weights {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (w₁ w₂ : Fin d → ℝ) (s : Fin (N + 1) → ℝ) :
    linearVFA ψ (w₁ + w₂) s = linearVFA ψ w₁ s + linearVFA ψ w₂ s := by
  simp only [linearVFA_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem continuous_linearVFA {N d : ℕ} {ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hψ : ∀ k : Fin d, Continuous (fun s ↦ ψ s k)) (w : Fin d → ℝ) : Continuous (linearVFA ψ w) :=
  continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hψ k)

/-- Post-decision VFA `dirpVFA w s` over the `4 * (N + 1)` DIRP features. -/
noncomputable def dirpVFA {N : ℕ} (w : Fin (4 * (N + 1)) → ℝ) (s : Fin (N + 1) → ℝ) : ℝ :=
  linearVFA dirpFlatFeatureVec w s
lemma dirpVFA_def {N : ℕ} (w : Fin (4 * (N + 1)) → ℝ) (s : Fin (N + 1) → ℝ) :
    dirpVFA w s = linearVFA dirpFlatFeatureVec w s := rfl
@[simp, grind =] lemma dirpVFA_zero_arg {N : ℕ} (w : Fin (4 * (N + 1)) → ℝ) : dirpVFA w 0 = 0 := by
  simp [dirpVFA, linearVFA, dirpFlatFeatureVec]

/-- Explicit per-location and per-feature sum decomposition of `dirpVFA`. -/
theorem dirpVFA_eq_sum_locations {N : ℕ} (w : Fin (4 * (N + 1)) → ℝ) (s : Fin (N + 1) → ℝ) :
    dirpVFA w s =
      ∑ i : Fin (N + 1), ∑ m : Fin 4, w (finProdFinEquiv (m, i)) * locationFeature m (s i) := by
  rw [dirpVFA_def, linearVFA_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [dirpFlatFeatureVec_finProdFinEquiv]

/-- Continuity of `dirpVFA w` on `ℝ^{N + 1}` for every weight vector `w`. -/
theorem continuous_dirpVFA {N : ℕ} (w : Fin (4 * (N + 1)) → ℝ) : Continuous (dirpVFA w) :=
  continuous_linearVFA (fun k ↦ (continuous_apply k).comp continuous_dirpFlatFeatureVec) w

/-- Continuous linear functional representing the Fréchet derivative of `w ↦ linearVFA ψ w s`. -/
noncomputable def vfaWeightCLM {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin d, ψ s k • ContinuousLinearMap.proj (R := ℝ) k
@[simp, grind =] lemma vfaWeightCLM_apply {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) (u : Fin d → ℝ) : vfaWeightCLM ψ s u = linearVFA ψ u s := by
  simp only [vfaWeightCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    linearVFA_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact Fréchet differentiability of `w ↦ linearVFA ψ w s` with derivative `vfaWeightCLM ψ s`. -/
theorem hasFDerivAt_linearVFA {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) (w : Fin d → ℝ) :
    HasFDerivAt (fun w' : Fin d → ℝ ↦ linearVFA ψ w' s) (vfaWeightCLM ψ s) w := by
  rw [show (fun w' : Fin d → ℝ ↦ linearVFA ψ w' s) = vfaWeightCLM ψ s from
    funext fun w' ↦ (vfaWeightCLM_apply ψ s w').symm]
  exact (vfaWeightCLM ψ s).hasFDerivAt

/-- Exact coordinate partial derivative `∂(linearVFA ψ w s) / ∂(w k) = ψ s k`. -/
theorem deriv_linearVFA_update {N d : ℕ} (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (s : Fin (N + 1) → ℝ) (w : Fin d → ℝ) (k : Fin d) :
    deriv (fun wk : ℝ ↦ linearVFA ψ (Function.update w k wk) s) (w k) = ψ s k := by
  let rest : ℝ := ∑ j ∈ Finset.univ.erase k, w j * ψ s j
  have hfun : (fun wk : ℝ ↦ linearVFA ψ (Function.update w k wk) s) =
      fun wk : ℝ ↦ wk * ψ s k + rest := by
    ext wk; rw [linearVFA_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hfun]
  have hd : HasDerivAt (fun wk : ℝ ↦ wk * ψ s k + rest) (1 * ψ s k) (w k) :=
    ((hasDerivAt_id (w k)).mul_const (ψ s k)).add_const rest
  simp [hd.deriv]

/-- Global minimum attainment of the CRL greedy MIQP subproblem on `feasibleActionPairs inst x`. -/
theorem exists_isLeast_crlActionMIP {N : ℕ} (inst : DIRPInstance N)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst) (w : Fin (4 * (N + 1)) → ℝ) :
    ∃ ab ∈ feasibleActionPairs inst x,
      IsLeast ((fun p ↦ actionCost inst p.1 p.2 + dirpVFA w (postDecisionState x p.1)) ''
        feasibleActionPairs inst x)
        (actionCost inst ab.1 ab.2 + dirpVFA w (postDecisionState x ab.1)) :=
  exists_isLeast_actionCost_add_on_feasibleActionPairs inst x (feasibleActionPairs_nonempty hx)
    (dirpVFA w) (continuous_dirpVFA w)

/-- Differential temporal-difference error `δ = c_s(φ) + c_x(a, b) + v̂_w(s') - c̄ - v̂_w(s)`. -/
noncomputable def crlTDError {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) : ℝ :=
  stochCost inst st.postState φ + actionCost inst a b +
    linearVFA ψ st.weights sNext - st.avgCost - linearVFA ψ st.weights st.postState
lemma crlTDError_def {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    crlTDError inst ψ st φ a b sNext = stochCost inst st.postState φ + actionCost inst a b +
      linearVFA ψ st.weights sNext - st.avgCost - linearVFA ψ st.weights st.postState := rfl

/-- Single online learning iteration updating `(c̄, w, z, s)` with step size `α` and decay `lam`. -/
noncomputable def crlStep {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) : CRLLearnerState N d :=
  let δ := crlTDError inst ψ st φ a b sNext
  let z' := lam • st.eligTrace + ψ st.postState
  ⟨st.avgCost + α * δ, st.weights + (α * δ) • z', z', sNext⟩
@[simp, grind =] lemma crlStep_avgCost {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    (crlStep inst ψ α lam st φ a b sNext).avgCost =
      st.avgCost + α * crlTDError inst ψ st φ a b sNext := rfl
@[simp, grind =] lemma crlStep_eligTrace {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    (crlStep inst ψ α lam st φ a b sNext).eligTrace = lam • st.eligTrace + ψ st.postState := rfl
@[simp, grind =] lemma crlStep_weights {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    (crlStep inst ψ α lam st φ a b sNext).weights = st.weights +
      (α * crlTDError inst ψ st φ a b sNext) • (lam • st.eligTrace + ψ st.postState) := rfl
@[simp, grind =] lemma crlStep_postState {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    (crlStep inst ψ α lam st φ a b sNext).postState = sNext := rfl

/-- Zero temporal-difference error leaves both `avgCost` and `weights` stationary. -/
theorem crlStep_stationary_of_tdError_eq_zero {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ)
    (hδ : crlTDError inst ψ st φ a b sNext = 0) :
    (crlStep inst ψ α lam st φ a b sNext).avgCost = st.avgCost ∧
      (crlStep inst ψ α lam st φ a b sNext).weights = st.weights := by simp [hδ]

/-- Convex-combination representation of the updated average-cost baseline `c̄'`. -/
theorem crlStep_avgCost_eq_convex_comb {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (α lam : ℝ) (st : CRLLearnerState N d)
    (φ a : Fin (N + 1) → ℝ) (b : Fin N → ℕ) (sNext : Fin (N + 1) → ℝ) :
    (crlStep inst ψ α lam st φ a b sNext).avgCost = (1 - α) * st.avgCost +
      α * (stochCost inst st.postState φ + actionCost inst a b +
        linearVFA ψ st.weights sNext - linearVFA ψ st.weights st.postState) := by
  rw [crlStep_avgCost, crlTDError_def]; ring

/-- Multi-period CRL learner trajectory starting from `st0`. -/
noncomputable def crlTrajectory {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (αSeq : ℕ → ℝ) (lam : ℝ) (st0 : CRLLearnerState N d)
    (φSeq aSeq : ℕ → Fin (N + 1) → ℝ) (bSeq : ℕ → Fin N → ℕ)
    (sNextSeq : ℕ → Fin (N + 1) → ℝ) : ℕ → CRLLearnerState N d
  | 0 => st0
  | t + 1 => crlStep inst ψ (αSeq t) lam
      (crlTrajectory inst ψ αSeq lam st0 φSeq aSeq bSeq sNextSeq t)
      (φSeq t) (aSeq t) (bSeq t) (sNextSeq t)
@[simp, grind =] lemma crlTrajectory_zero {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (αSeq : ℕ → ℝ) (lam : ℝ) (st0 : CRLLearnerState N d)
    (φSeq aSeq : ℕ → Fin (N + 1) → ℝ) (bSeq : ℕ → Fin N → ℕ)
    (sNextSeq : ℕ → Fin (N + 1) → ℝ) :
    crlTrajectory inst ψ αSeq lam st0 φSeq aSeq bSeq sNextSeq 0 = st0 := rfl
@[simp, grind =] lemma crlTrajectory_succ {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (αSeq : ℕ → ℝ) (lam : ℝ) (st0 : CRLLearnerState N d)
    (φSeq aSeq : ℕ → Fin (N + 1) → ℝ) (bSeq : ℕ → Fin N → ℕ)
    (sNextSeq : ℕ → Fin (N + 1) → ℝ) (t : ℕ) :
    crlTrajectory inst ψ αSeq lam st0 φSeq aSeq bSeq sNextSeq (t + 1) =
      crlStep inst ψ (αSeq t) lam (crlTrajectory inst ψ αSeq lam st0 φSeq aSeq bSeq sNextSeq t)
        (φSeq t) (aSeq t) (bSeq t) (sNextSeq t) := rfl

/-- Closed-form geometric expansion `z_t = ∑_{k=0}^{t-1} λ^{t-1-k} ψ(s_k)` of the eligibility trace
after `t` CRL steps from `initCRLLearnerState s0`. -/
theorem eligTrace_iterate_eq_sum {N d : ℕ} (inst : DIRPInstance N)
    (ψ : (Fin (N + 1) → ℝ) → Fin d → ℝ) (αSeq : ℕ → ℝ) (lam : ℝ) (s0 : Fin (N + 1) → ℝ)
    (φSeq aSeq : ℕ → Fin (N + 1) → ℝ) (bSeq : ℕ → Fin N → ℕ)
    (sNextSeq : ℕ → Fin (N + 1) → ℝ) (t : ℕ) :
    (crlTrajectory inst ψ αSeq lam (initCRLLearnerState s0) φSeq aSeq bSeq sNextSeq t).eligTrace =
      ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) •
        ψ (crlTrajectory inst ψ αSeq lam (initCRLLearnerState s0)
          φSeq aSeq bSeq sNextSeq k).postState := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [crlTrajectory_succ, crlStep_eligTrace, ih, Finset.smul_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl
    have hlt := Finset.mem_range.mp hk
    rw [smul_smul, show t - k = t - 1 - k + 1 by omega, pow_succ']

/-- Generalized harmonic learning-rate schedule `α_t = κ / (B + t)` for 0-indexed step `t : ℕ`. -/
noncomputable def harmonicLearningRate (κ B : ℝ) (t : ℕ) : ℝ := κ / (B + (t : ℝ))
lemma harmonicLearningRate_def (κ B : ℝ) (t : ℕ) :
    harmonicLearningRate κ B t = κ / (B + (t : ℝ)) := rfl
theorem harmonicLearningRate_one_indexed (κ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    harmonicLearningRate κ 5000 (t - 1) = κ / (5000 + (t : ℝ) - 1) := by
  rw [harmonicLearningRate_def, Nat.cast_sub ht]; ring
theorem harmonicLearningRate_pos {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) (t : ℕ) :
    0 < harmonicLearningRate κ B t := by rw [harmonicLearningRate_def]; positivity
theorem strictAnti_harmonicLearningRate {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) :
    StrictAnti (harmonicLearningRate κ B) := fun t₁ t₂ hlt ↦ by
  rw [harmonicLearningRate_def, harmonicLearningRate_def]
  exact div_lt_div_of_pos_left hκ (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hlt])

/-- Convergence of `harmonicLearningRate κ B t` to `0` as `t → ∞`. -/
theorem tendsto_harmonicLearningRate_atTop (κ B : ℝ) :
    Filter.Tendsto (harmonicLearningRate κ B) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun t : ℕ ↦ (B + (t : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop B tendsto_natCast_atTop_atTop)
  change Filter.Tendsto (fun t : ℕ ↦ κ / (B + (t : ℝ))) Filter.atTop (nhds 0)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := κ)).mul hinv

/-- First Robbins--Monro condition: `∑_t harmonicLearningRate κ B t = ∞` for `0 < κ` and `0 < B`. -/
theorem not_summable_harmonicLearningRate {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) :
    ¬ Summable (harmonicLearningRate κ B) := by
  intro hsum; obtain ⟨M, hM⟩ := exists_nat_ge B; let K : ℕ := M + 1
  have hdom : Summable (fun t : ℕ ↦ κ * ((t + K : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hsum
    rw [harmonicLearningRate_def, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hκ.le (by positivity) (by push_cast [K]; linarith)
  have hinv : Summable (fun t : ℕ ↦ ((t + K : ℕ) : ℝ)⁻¹) := by
    simpa [mul_assoc, inv_mul_cancel_left₀ hκ.ne'] using hdom.mul_left κ⁻¹
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff K).mp hinv)

/-- Second Robbins--Monro condition: `∑_t (harmonicLearningRate κ B t)² < ∞` for `0 < B`. -/
theorem summable_sq_harmonicLearningRate (κ : ℝ) {B : ℝ} (hB : 0 < B) :
    Summable (fun t : ℕ ↦ (harmonicLearningRate κ B t) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (hp2.mul_left (κ ^ 2))
  rw [harmonicLearningRate_def, div_pow, ← div_eq_mul_inv]
  have h1 : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left (sq_nonneg κ) (by positivity) (by nlinarith)

/-- Exponential `ε`-greedy exploration schedule `ε_t = r^t` and default base `0.999983`. -/
noncomputable def explorationRate (r : ℝ) (t : ℕ) : ℝ := r ^ t
lemma explorationRate_def (r : ℝ) (t : ℕ) : explorationRate r t = r ^ t := rfl
/-- Default geometric exploration decay base `0.999983` used in the CRL computational schedule. -/
noncomputable def baseExplorationDecay : ℝ := 0.999983
theorem explorationRate_pos {r : ℝ} (hr0 : 0 < r) (t : ℕ) : 0 < explorationRate r t := pow_pos hr0 t
theorem explorationRate_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℕ) :
    explorationRate r t ≤ 1 := pow_le_one₀ hr0 hr1
theorem strictAnti_explorationRate {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictAnti (explorationRate r) := fun _ _ hlt ↦ pow_lt_pow_right_of_lt_one₀ hr0 hr1 hlt
theorem tendsto_explorationRate_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (explorationRate r) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
theorem baseExplorationDecay_bounds : 0 < baseExplorationDecay ∧ baseExplorationDecay < 1 := by
  norm_num [baseExplorationDecay]

end ConstrainedRL

/-! ### 6. Supply & Fleet Coupling vs. Abundant-Resource Decoupling and Concrete Non-Vacuity -/

section CouplingAndWitnesses

private lemma minVehicles_mono {C u v : ℝ} (hC : 0 < C) (huv : u ≤ v) :
    minVehicles C u ≤ minVehicles C v :=
  (minVehicles_le_iff hC).mpr (huv.trans (le_mul_minVehicles hC))

/-- Abundant-Resource Decoupling: when remaining supplier stock `x 0 - a0` and fleet size cover
simultaneous order-up-to-capacity replenishment across all customers, membership of `a` with
`a 0 = a0` in `feasibleActionSet inst x` factors into independent intervals `[0, Uᵢ - xᵢ]`. -/
theorem mem_feasibleActionSet_iff_abundant {N : ℕ} {inst : DIRPInstance N}
    {x : Fin (N + 1) → ℝ} (hC : 0 < inst.vehicleCap) {a0 : ℝ} (ha0_nonneg : 0 ≤ a0)
    (hSupply : ∑ i : Fin N, (inst.cap i.succ - x i.succ) ≤ x 0 - a0)
    (hFleet : ∑ i : Fin N, minVehicles inst.vehicleCap (inst.cap i.succ - x i.succ) ≤
      inst.fleetSize)
    {a : Fin (N + 1) → ℝ} (ha0 : a 0 = a0) :
    a ∈ feasibleActionSet inst x ↔
      ∀ i : Fin N, 0 ≤ a i.succ ∧ a i.succ ≤ inst.cap i.succ - x i.succ := by
  rw [mem_feasibleActionSet_iff_minVehicles hC]
  refine ⟨fun ⟨_, hcust, hnonneg, _⟩ i ↦ ⟨hnonneg i.succ, by linarith [hcust i]⟩, fun hbox ↦ ?_⟩
  refine ⟨?_, fun i ↦ by linarith [(hbox i).2], ?_, ?_⟩
  · rw [Fin.sum_univ_succ, ha0]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hbox i).2]
  · exact fun j ↦ Fin.cases (by simpa [ha0] using ha0_nonneg) (fun i ↦ (hbox i).1) j
  · exact (Finset.sum_le_sum fun i _ ↦ minVehicles_mono hC (hbox i).2).trans hFleet

/-- Under abundant supplier stock and fleet size at any `x ∈ stateSpace inst`, the full
order-up-to-capacity allocation `Fin.cons a0 (fun i ↦ Uᵢ - xᵢ)` belongs to `feasibleActionSet`. -/
theorem orderUpTo_mem_feasibleActionSet_of_abundant {N : ℕ} {inst : DIRPInstance N}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ stateSpace inst) (hC : 0 < inst.vehicleCap)
    {a0 : ℝ} (ha0_nonneg : 0 ≤ a0)
    (hSupply : ∑ i : Fin N, (inst.cap i.succ - x i.succ) ≤ x 0 - a0)
    (hFleet : ∑ i : Fin N, minVehicles inst.vehicleCap (inst.cap i.succ - x i.succ) ≤
      inst.fleetSize) :
    Fin.cons a0 (fun i : Fin N ↦ inst.cap i.succ - x i.succ) ∈ feasibleActionSet inst x := by
  rw [mem_feasibleActionSet_iff_abundant hC ha0_nonneg hSupply hFleet rfl]
  exact fun i ↦ ⟨sub_nonneg.mpr (le_cap_of_mem_stateSpace hx i.succ), le_rfl⟩

/-- Scarce-Fleet Coupling on `viBenchmarkInstance`: at full supplier stock `x = (13.5, 0, 0, 0)`,
`a₁ = (0, 4, 0, 0)` and `a₂ = (0, 0, 4, 4)` are individually feasible, yet their coordinatewise
combination `(0, 4, 4, 4)` is infeasible because `3` dispatches exceed `fleetSize = 2`. -/
theorem scarce_fleet_coupling_viBenchmarkInstance :
    let x : Fin 4 → ℝ := ![13.5, 0, 0, 0]
    let a₁ : Fin 4 → ℝ := ![0, 4, 0, 0]
    let a₂ : Fin 4 → ℝ := ![0, 0, 4, 4]
    let aComb : Fin 4 → ℝ := fun j ↦ max (a₁ j) (a₂ j)
    x ∈ stateSpace viBenchmarkInstance ∧
      a₁ ∈ feasibleActionSet viBenchmarkInstance x ∧
      a₂ ∈ feasibleActionSet viBenchmarkInstance x ∧
      (∑ j : Fin 4, aComb j ≤ x 0) ∧
      (∀ i : Fin 3, x i.succ + aComb i.succ ≤ viBenchmarkInstance.cap i.succ) ∧
      aComb ∉ feasibleActionSet viBenchmarkInstance x := by
  intro x a₁ a₂ aComb
  have hcap : viBenchmarkInstance.cap = ![13.5, 6, 6, 6] := rfl
  have hC : viBenchmarkInstance.vehicleCap = 5.625 := rfl
  have hq : viBenchmarkInstance.fleetSize = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_stateSpace_iff, hcap]; intro j; fin_cases j <;> norm_num [x]
  · refine mem_feasibleActionSet_iff.mpr ⟨![1, 0, 0], ?_⟩
    rw [isFeasibleActionPair_iff, hcap, hC, hq]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [x, a₁],
      fun i ↦ by fin_cases i <;> norm_num [x, a₁],
      fun i ↦ by fin_cases i <;> norm_num [a₁], by decide,
      fun j ↦ by fin_cases j <;> norm_num [a₁]⟩
  · refine mem_feasibleActionSet_iff.mpr ⟨![0, 1, 1], ?_⟩
    rw [isFeasibleActionPair_iff, hcap, hC, hq]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [x, a₂],
      fun i ↦ by fin_cases i <;> norm_num [x, a₂],
      fun i ↦ by fin_cases i <;> norm_num [a₂], by decide,
      fun j ↦ by fin_cases j <;> norm_num [a₂]⟩
  · rw [Fin.sum_univ_four]; norm_num [x, a₁, a₂, aComb]
  · rw [hcap]; intro i; fin_cases i <;> norm_num [x, a₁, a₂, aComb]
  · rw [mem_feasibleActionSet_iff]; rintro ⟨b, hb⟩
    rw [isFeasibleActionPair_iff, hC, hq] at hb; rcases hb with ⟨_, _, htruck, hfleet, _⟩
    have hbpos : ∀ i : Fin 3, 1 ≤ b i := fun i ↦ by
      by_contra hlt; have hz : b i = 0 := by omega
      have ht := htruck i; rw [hz] at ht; fin_cases i <;> norm_num [a₁, a₂, aComb] at ht
    rw [Fin.sum_univ_three] at hfleet; linarith [hbpos 0, hbpos 1, hbpos 2]

/-- Scarce-Supply Coupling on `viBenchmarkInstance`: at limited supplier stock `x = (3, 0, 0, 0)`,
`a₁ = (0, 3, 0, 0)` and `a₂ = (0, 0, 3, 0)` each use `1` vehicle, yet their coordinatewise
combination `(0, 3, 3, 0)` violates supplier stock availability `6 > 3`. -/
theorem scarce_supply_coupling_viBenchmarkInstance :
    let x : Fin 4 → ℝ := ![3, 0, 0, 0]
    let a₁ : Fin 4 → ℝ := ![0, 3, 0, 0]
    let a₂ : Fin 4 → ℝ := ![0, 0, 3, 0]
    let aComb : Fin 4 → ℝ := fun j ↦ max (a₁ j) (a₂ j)
    x ∈ stateSpace viBenchmarkInstance ∧
      a₁ ∈ feasibleActionSet viBenchmarkInstance x ∧
      a₂ ∈ feasibleActionSet viBenchmarkInstance x ∧
      aComb ∉ feasibleActionSet viBenchmarkInstance x := by
  intro x a₁ a₂ aComb
  have hcap : viBenchmarkInstance.cap = ![13.5, 6, 6, 6] := rfl
  have hC : viBenchmarkInstance.vehicleCap = 5.625 := rfl
  have hq : viBenchmarkInstance.fleetSize = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_stateSpace_iff, hcap]; intro j; fin_cases j <;> norm_num [x]
  · refine mem_feasibleActionSet_iff.mpr ⟨![1, 0, 0], ?_⟩
    rw [isFeasibleActionPair_iff, hcap, hC, hq]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [x, a₁],
      fun i ↦ by fin_cases i <;> norm_num [x, a₁],
      fun i ↦ by fin_cases i <;> norm_num [a₁], by decide,
      fun j ↦ by fin_cases j <;> norm_num [a₁]⟩
  · refine mem_feasibleActionSet_iff.mpr ⟨![0, 1, 0], ?_⟩
    rw [isFeasibleActionPair_iff, hcap, hC, hq]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [x, a₂],
      fun i ↦ by fin_cases i <;> norm_num [x, a₂],
      fun i ↦ by fin_cases i <;> norm_num [a₂], by decide,
      fun j ↦ by fin_cases j <;> norm_num [a₂]⟩
  · rw [mem_feasibleActionSet_iff]; rintro ⟨_, hb⟩
    have hsum := hb.sum_le_supplier
    rw [Fin.sum_univ_four] at hsum; norm_num [x, a₁, a₂, aComb] at hsum

/-- Three-customer, two-vehicle DIRP instance with closed-form stochastic Bellman pair. -/
noncomputable def stochasticWitnessInstance : DIRPInstance 3 :=
  ⟨![10, 4, 4, 4], 4, 2, 15, 1.5, ![2, 4, 6], 20, 2, 4, 15⟩
/-- Non-degenerate two-point supply (`{2, 4}`) and customer demand (`{4, 6}`) realizations. -/
def stochasticWitnessVal (j : Fin 4) (b : Bool) : ℝ :=
  if j = 0 then (if b then 4 else 2) else (if b then 6 else 4)
/-- Closed-form differential value function `V(x) = -20 x₀ - 15 (x₁ + x₂ + x₃)`. -/
noncomputable def stochasticWitnessValue (x : Fin 4 → ℝ) : ℝ :=
  -20 * x 0 - 15 * ∑ i : Fin 3, x i.succ

theorem isWellPosedDIRP_stochasticWitnessInstance : IsWellPosedDIRP stochasticWitnessInstance := by
  rw [isWellPosedDIRP_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [stochasticWitnessInstance],
    by norm_num [stochasticWitnessInstance], by norm_num [stochasticWitnessInstance],
    by norm_num [stochasticWitnessInstance],
    fun i ↦ by fin_cases i <;> norm_num [stochasticWitnessInstance],
    by norm_num [stochasticWitnessInstance], by norm_num [stochasticWitnessInstance],
    by norm_num [stochasticWitnessInstance], by norm_num [stochasticWitnessInstance]⟩

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ ω : Fin 3 → Bool, f ω = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f ![b0, b1, b2] := by
  rw [sum_pi_fin_succ]; refine Finset.sum_congr rfl fun b0 _ ↦ ?_
  rw [sum_pi_fin_succ]; refine Finset.sum_congr rfl fun b1 _ ↦ ?_
  rw [sum_pi_fin_succ]; refine Finset.sum_congr rfl fun b2 _ ↦ ?_
  have huniq : Unique (Fin 0 → Bool) := inferInstance
  rw [Fintype.sum_unique]; congr 1; ext i; fin_cases i <;> rfl

/-- Joint non-vacuity of `IsWellPosedDIRP`, `IsProbWeights`, nonnegative stochastic support, and
`IsAvgCostBellmanPair` on the 3-customer, 2-vehicle `stochasticWitnessInstance` (`g = 171`). -/
theorem isAvgCostBellmanPair_stochasticWitness :
    Optimization.IsProbWeights (Optimization.uniformWeights Bool) ∧
      (∀ j : Fin 4, ∀ b : Bool, 0 ≤ stochasticWitnessVal j b) ∧
      IsAvgCostBellmanPair (Φ := fun _ ↦ Bool) stochasticWitnessInstance
        (fun _ ↦ Optimization.uniformWeights Bool) stochasticWitnessVal 171
        stochasticWitnessValue := by
  have hp : ∀ _ : Fin 4, Optimization.IsProbWeights (Optimization.uniformWeights Bool) :=
    fun _ ↦ Optimization.isProbWeights_uniformWeights Bool
  have hval : ∀ j : Fin 4, ∀ b : Bool, 0 ≤ stochasticWitnessVal j b := by
    intro j b; fin_cases j <;> cases b <;> norm_num [stochasticWitnessVal]
  have hVcont : Continuous stochasticWitnessValue :=
    (continuous_const.mul (continuous_apply 0)).sub
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i.succ))
  refine ⟨Optimization.isProbWeights_uniformWeights Bool, hval,
    isAvgCostBellmanPair_iff.mpr ⟨hVcont, fun x hx ↦ ?_⟩⟩
  have hPost : ∀ s ∈ stateSpace stochasticWitnessInstance,
      postExpectationOp (Φ := fun _ ↦ Bool) stochasticWitnessInstance
        (fun _ ↦ Optimization.uniformWeights Bool) stochasticWitnessVal
        stochasticWitnessValue s =
      -20 * s 0 - 15 * (∑ i : Fin 3, s i.succ) + 165 +
        (min (s 0 + 2) 10 + min (s 0 + 4) 10) := by
    intro s hs; rw [← viDecomposedSweep_eq_postExpectationOp stochasticWitnessInstance hp]
    have hs_le : ∀ i : Fin 3, s i.succ ≤ 4 := fun i ↦ by
      have hcap : stochasticWitnessInstance.cap = ![10, 4, 4, 4] := rfl
      have h := le_cap_of_mem_stateSpace hs i.succ; rw [hcap] at h; fin_cases i <;> simpa using h
    have hcpos : ∀ i : Fin 3, ∀ b : Bool,
        posPart (s i.succ - stochasticWitnessVal i.succ b) = 0 := fun i b ↦ by
      apply posPart_of_nonpos; have hle := hs_le i
      cases b <;> simp [stochasticWitnessVal, Fin.succ_ne_zero] <;> linarith
    have hcneg : ∀ i : Fin 3, ∀ b : Bool, negPart (s i.succ - stochasticWitnessVal i.succ b) =
        stochasticWitnessVal i.succ b - s i.succ := fun i b ↦ by
      rw [negPart_of_nonpos]; · ring
      · have hle := hs_le i; cases b <;> simp [stochasticWitnessVal, Fin.succ_ne_zero] <;> linarith
    have hV1 : ∀ u0 : ℝ, viAllCustomersSweep (Φ := fun _ ↦ Bool) stochasticWitnessInstance
        (fun _ ↦ Optimization.uniformWeights Bool) stochasticWitnessVal
        stochasticWitnessValue (Function.update s 0 u0) =
        -20 * u0 + 225 - 15 * ∑ i : Fin 3, s i.succ := by
      intro u0; rw [viAllCustomersSweep_eq_sum stochasticWitnessInstance hp]
      have hterm : ∀ ωc : Fin 3 → Bool,
          ((∑ i : Fin 3, custStochCost stochasticWitnessInstance
              ((Function.update s 0 u0) i.succ) (stochasticWitnessVal i.succ (ωc i))) +
            stochasticWitnessValue (Fin.cons ((Function.update s 0 u0) 0)
              (fun i : Fin 3 ↦ posPart ((Function.update s 0 u0) i.succ -
                stochasticWitnessVal i.succ (ωc i))))) =
          -20 * u0 - 15 * (∑ i : Fin 3, s i.succ) +
            15 * ∑ i : Fin 3, stochasticWitnessVal i.succ (ωc i) := fun ωc ↦ by
        have hupds : ∀ i : Fin 3, (Function.update s 0 u0) i.succ = s i.succ :=
          fun i ↦ by simp [Fin.succ_ne_zero]
        simp only [Function.update_self, hupds, hcpos, custStochCost_def, hcneg,
          stochasticWitnessValue, Fin.cons_zero, Fin.cons_succ]
        change (∑ i : Fin 3, (4 * 0 + 15 * (stochasticWitnessVal i.succ (ωc i) - s i.succ))) +
          (-20 * u0 - 15 * ∑ i : Fin 3, 0) = _
        simp only [Fin.sum_univ_three]; ring
      simp_rw [hterm]; rw [sum_fin3_bool]
      simp only [Fintype.sum_bool, Fin.prod_univ_three, Fin.sum_univ_three,
        Optimization.uniformWeights_apply, Fintype.card_bool, stochasticWitnessVal,
        Fin.succ_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num; ring
    rw [viDecomposedSweep_def, viSupplierStep_def]
    simp only [Fintype.sum_bool, Optimization.uniformWeights_apply, Fintype.card_bool, hV1,
      supplierStochCost_def, stochasticWitnessVal, ↓reduceIte]
    have hsale : stochasticWitnessInstance.salePrice = 20 ∧
        stochasticWitnessInstance.supplierHoldCost = 2 ∧
        stochasticWitnessInstance.cap 0 = 10 := ⟨rfl, rfl, rfl⟩
    have hex₁ : min (s 0 + 4) 10 + posPart (s 0 + 4 - 10) = s 0 + 4 := by
      simpa [hsale.2.2] using nextPreDecisionState_zero_add_excess stochasticWitnessInstance s
        (Fin.cons 4 (fun _ ↦ 0))
    have hex₂ : min (s 0 + 2) 10 + posPart (s 0 + 2 - 10) = s 0 + 2 := by
      simpa [hsale.2.2] using nextPreDecisionState_zero_add_excess stochasticWitnessInstance s
        (Fin.cons 2 (fun _ ↦ 0))
    rw [hsale.1, hsale.2.1, hsale.2.2]; norm_num at hex₁ hex₂ ⊢; linarith
  have hPostCont := continuous_postExpectationOp stochasticWitnessInstance
    (fun _ ↦ Optimization.uniformWeights Bool) stochasticWitnessVal hVcont
  let aOpt : Fin 4 → ℝ := ![x 0, 0, 0, 0]
  have haOpt_feas : (aOpt, (0 : Fin 3 → ℕ)) ∈ feasibleActionPairs stochasticWitnessInstance x := by
    rw [mem_feasibleActionPairs_iff, isFeasibleActionPair_iff]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [aOpt], fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> simp [aOpt], by simp, fun j ↦ ?_⟩
    · have hle := le_cap_of_mem_stateSpace hx i.succ; fin_cases i <;> simpa [aOpt] using hle
    · have hx0 := nonneg_of_mem_stateSpace hx 0; fin_cases j <;> simp [aOpt, hx0]
  apply le_antisymm
  · rw [preBellmanOp_apply, le_preMinOp_iff hx hPostCont]
    intro ab hab
    have hs := postDecisionState_mem_stateSpace hx ⟨ab.2, mem_feasibleActionPairs_iff.mp hab⟩
    have hs0_nonneg : 0 ≤ postDecisionState x ab.1 0 := nonneg_of_mem_stateSpace hs 0
    have hmin2 : 2 ≤ min (postDecisionState x ab.1 0 + 2) 10 := le_min (by linarith) (by norm_num)
    have hmin4 : 4 ≤ min (postDecisionState x ab.1 0 + 4) 10 := le_min (by linarith) (by norm_num)
    have htr : 0 ≤ ∑ i : Fin 3, transportCost stochasticWitnessInstance i (ab.2 i) :=
      Finset.sum_nonneg fun i _ ↦
        isWellPosedDIRP_stochasticWitnessInstance.transportCost_nonneg i (ab.2 i)
    have ha0 : 0 ≤ ab.1 1 := (mem_feasibleActionPairs_iff.mp hab).action_nonneg 1
    have ha1 : 0 ≤ ab.1 2 := (mem_feasibleActionPairs_iff.mp hab).action_nonneg 2
    have ha2 : 0 ≤ ab.1 3 := (mem_feasibleActionPairs_iff.mp hab).action_nonneg 3
    have hsp : stochasticWitnessInstance.salePrice = 20 := rfl
    rw [hPost _ hs, actionCost_def, hsp, stochasticWitnessValue]
    have hsum4 : ∑ j : Fin 4, ab.1 j = ab.1 0 + ab.1 1 + ab.1 2 + ab.1 3 := Fin.sum_univ_four ab.1
    rw [Fin.sum_univ_three] at htr
    simp only [postDecisionState_zero, postDecisionState_succ, Fin.sum_univ_three] at hmin2 hmin4 ⊢
    rw [hsum4] at hmin2 hmin4 ⊢
    change 171 + (-20 * x 0 - 15 * (x 1 + x 2 + x 3)) ≤
      -20 * ab.1 0 + (transportCost stochasticWitnessInstance 0 (ab.2 0) +
        transportCost stochasticWitnessInstance 1 (ab.2 1) +
        transportCost stochasticWitnessInstance 2 (ab.2 2)) +
      (-20 * (x 0 - (ab.1 0 + ab.1 1 + ab.1 2 + ab.1 3)) -
        15 * (x 1 + ab.1 1 + (x 2 + ab.1 2) + (x 3 + ab.1 3)) + 165 +
        (min (x 0 - (ab.1 0 + ab.1 1 + ab.1 2 + ab.1 3) + 2) 10 +
          min (x 0 - (ab.1 0 + ab.1 1 + ab.1 2 + ab.1 3) + 4) 10))
    linarith
  · have hub : preMinOp stochasticWitnessInstance _ x ≤
        actionCost stochasticWitnessInstance aOpt 0 +
          postExpectationOp (Φ := fun _ ↦ Bool) stochasticWitnessInstance
            (fun _ ↦ Optimization.uniformWeights Bool) stochasticWitnessVal
            stochasticWitnessValue (postDecisionState x aOpt) :=
      preMinOp_le_of_mem_feasibleActionPairs hPostCont haOpt_feas
    have hsOpt : postDecisionState x aOpt ∈ stateSpace stochasticWitnessInstance :=
      postDecisionState_mem_stateSpace hx ⟨0, mem_feasibleActionPairs_iff.mp haOpt_feas⟩
    have hsOpt0 : postDecisionState x aOpt 0 = 0 := by
      rw [postDecisionState_zero, Fin.sum_univ_four]; norm_num [aOpt]
    have hact0 : actionCost stochasticWitnessInstance aOpt 0 = -20 * x 0 := by
      rw [actionCost_def, Fin.sum_univ_three]
      change -20 * aOpt 0 + (transportCost stochasticWitnessInstance 0 0 +
        transportCost stochasticWitnessInstance 1 0 +
        transportCost stochasticWitnessInstance 2 0) = -20 * x 0
      simp only [transportCost_zero]; norm_num [aOpt]
    have hvalOpt := hPost (postDecisionState x aOpt) hsOpt
    rw [hsOpt0, Fin.sum_univ_three] at hvalOpt
    have hp1 : postDecisionState x aOpt (Fin.succ 0) = x 1 := by
      rw [postDecisionState_succ]; change x 1 + aOpt 1 = x 1; norm_num [aOpt]
    have hp2 : postDecisionState x aOpt (Fin.succ 1) = x 2 := by
      rw [postDecisionState_succ]; change x 2 + aOpt 2 = x 2; norm_num [aOpt]
    have hp3 : postDecisionState x aOpt (Fin.succ 2) = x 3 := by
      rw [postDecisionState_succ]; change x 3 + aOpt 3 = x 3; norm_num [aOpt]
    rw [hp1, hp2, hp3] at hvalOpt; norm_num at hvalOpt
    rw [preBellmanOp_apply, stochasticWitnessValue, Fin.sum_univ_three]
    change preMinOp _ _ x ≤ 171 + (-20 * x 0 - 15 * (x 1 + x 2 + x 3))
    linarith

end CouplingAndWitnesses

end Papers.arxiv_2503_05276
