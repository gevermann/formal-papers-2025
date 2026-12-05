module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2507_22335.DecoupledChains

/-!
# Bilevel Equivalence and Stationary Pure Nash Equilibrium

Bilevel reformulation, inner pseudo-variance decoupling, and existence of a stationary
deterministic optimal policy that is simultaneously a stationary pure Nash equilibrium for Li Xia's
preprint *Team Variance Optimization of $n$-Player Stochastic Games with Separately Controlled
Chains* (`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Inner subproblems**:
   `optimalPlayerPseudoVar`, `optimalPlayerPseudoPolicy`, and `optimalTeamPseudoVar`, with
   `IsLeast` and `sInf` characterizations over history-dependent and stationary policies.
2. **Global team variance minimum and bilevel equivalence**:
   `optimalTeamVar`, `optimalTeamPolicy`, lower bounds, bilevel equivalence (on both decoupled
   `teamHistoryVar` and coupled joint-chain `jointTeamHistoryVar`), and min-min interchangeability.
3. **Existence of a stationary deterministic optimal pure Nash equilibrium**:
   `IsPureStationaryTeamNashEq`, `IsMixedStationaryTeamNashEq`, `IsHistoryTeamNashEq`, and
   existence under `IsUnichainMDP` and `IsErgodicMDP`.

## Main declarations

* `optimalPlayerPseudoVar`, `optimalPlayerPseudoPolicy`,
  `playerPseudoVar_optimalPlayerPseudoPolicy`, `optimalTeamPseudoVar`,
  `isLeast_playerHistoryPseudoVar`, `isLeast_playerPseudoVar_stochastic`,
  `isLeast_playerPseudoVar_deterministic`, `isLeast_teamHistoryPseudoVar`,
  `isLeast_teamPseudoVar_stochastic`, `isLeast_teamPseudoVar_deterministic`,
  `sInf_teamHistoryPseudoVar_eq_sum_sInf_playerHistoryPseudoVar`.
* `optimalTeamVar`, `optimalTeamPolicy`, `teamVar_optimalTeamPolicy`,
  `optimalTeamVar_le_teamVar_deterministic`, `optimalTeamVar_le_optimalTeamPseudoVar`,
  `optimalTeamVar_le_teamHistoryVar`, `optimalTeamVar_le_teamVar_stochastic`,
  `optimalTeamPseudoVar_teamMean_optimalTeamPolicy`, `isLeast_range_optimalTeamPseudoVar`,
  `isLeast_teamHistoryVar`, `isLeast_teamVar_stochastic`, `isLeast_teamVar_deterministic`,
  `isLeast_bilevel_teamHistoryPseudoVar`,
  `sInf_teamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar`,
  `sInf_jointTeamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar`,
  `sInf_teamHistoryVar_eq_sInf_sum_sInf_playerPseudoVar_deterministic`,
  `sInf_min_interchange_teamHistoryPseudoVar`, `bilevel_teamHistoryVar_eq_of_isErgodicMDP`.
* `IsPureStationaryTeamNashEq`, `isPureStationaryTeamNashEq_iff_update`,
  `IsMixedStationaryTeamNashEq`, `isMixedStationaryTeamNashEq_iff_update`,
  `IsHistoryTeamNashEq`, `isHistoryTeamNashEq_iff_update`,
  `isHistoryTeamNashEq_optimalTeamPolicy`, `isMixedStationaryTeamNashEq_optimalTeamPolicy`,
  `isPureStationaryTeamNashEq_optimalTeamPolicy`,
  `exists_stationaryDeterministic_optimal_and_pureNashEq_unichain`,
  `exists_stationaryDeterministic_optimal_and_pureNashEq`,
  `exists_stationaryDeterministic_optimal_jointTeamHistoryVar`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* `\label{eq_prob0}`, `\label{eq_bilevelprob}`: `optimalTeamVar`, `isLeast_teamHistoryVar`,
  `isLeast_bilevel_teamHistoryPseudoVar`, `sInf_min_interchange_teamHistoryPseudoVar`.
* `\label{eq_subinnerprob}`, `\label{eq_innerprob}`: `optimalPlayerPseudoVar`,
  `optimalPlayerPseudoPolicy`, `optimalTeamPseudoVar`, `isLeast_playerHistoryPseudoVar`,
  `isLeast_teamHistoryPseudoVar`, `sInf_teamHistoryPseudoVar_eq_sum_sInf_playerHistoryPseudoVar`.
* `\label{theorem1}`, `\label{eq_bilevelprob2}`:
  `sInf_teamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar`,
  `sInf_jointTeamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar`,
  `sInf_teamHistoryVar_eq_sInf_sum_sInf_playerPseudoVar_deterministic`,
  `bilevel_teamHistoryVar_eq_of_isErgodicMDP`.
* `\label{theorem2}`: `isPureStationaryTeamNashEq_optimalTeamPolicy`,
  `exists_stationaryDeterministic_optimal_and_pureNashEq_unichain`,
  `exists_stationaryDeterministic_optimal_and_pureNashEq`,
  `exists_stationaryDeterministic_optimal_jointTeamHistoryVar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Finset Matrix ProbabilityTheory
open scoped BigOperators
/-! ### 1. Inner Subproblem Optimal Values, Greedy Policies, and Decoupling -/

section SinglePlayerInnerSubproblem

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Optimal single-player long-run pseudo variance for subproblem $\mathcal{M}_i(y)$ at `y`. -/
noncomputable def optimalPlayerPseudoVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) : ℝ := optimalAverageCost hU (fun s a ↦ (r s a - y) ^ 2)

lemma optimalPlayerPseudoVar_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) :
    optimalPlayerPseudoVar hU r = fun y ↦ optimalAverageCost hU (fun s a ↦ (r s a - y) ^ 2) := rfl

@[simp, grind =]
lemma optimalPlayerPseudoVar_apply {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (y : ℝ) : optimalPlayerPseudoVar hU r y = optimalAverageCost hU (fun s a ↦ (r s a - y) ^ 2) :=
  rfl

/-- Canonical greedy stationary deterministic policy attaining `optimalPlayerPseudoVar hU r y`. -/
noncomputable def optimalPlayerPseudoPolicy {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) : S → A := optimalAvgGreedyRule hU (fun s a ↦ (r s a - y) ^ 2)

lemma optimalPlayerPseudoPolicy_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (y : ℝ) :
    optimalPlayerPseudoPolicy hU r y = optimalAvgGreedyRule hU (fun s a ↦ (r s a - y) ^ 2) := rfl

/-- `optimalPlayerPseudoPolicy hU r y` attains `optimalPlayerPseudoVar hU r y`. -/
@[simp, grind =]
theorem playerPseudoVar_optimalPlayerPseudoPolicy {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) :
    playerPseudoVar r (hU.isUnichain_deterministic (optimalPlayerPseudoPolicy hU r y)) y =
      optimalPlayerPseudoVar hU r y := by
  rw [playerPseudoVar_apply, optimalPlayerPseudoPolicy_def, optimalPlayerPseudoVar_apply]
  exact policyAverageCost_optimalAvgGreedyRule hU (fun s a ↦ (r s a - y) ^ 2)

/-- For fixed `y : ℝ`, `optimalPlayerPseudoVar hU r y` is the least player pseudo variance over
convergent history-dependent policies. -/
theorem isLeast_playerHistoryPseudoVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) (y : ℝ) :
    IsLeast {v : ℝ | ∃ u : HistoryPolicy S A,
      IsConvergentHistoryPolicy P r ν₀ u ∧ v = playerHistoryPseudoVar P r ν₀ u y}
      (optimalPlayerPseudoVar hU r y) := by
  refine ⟨⟨HistoryPolicy.ofDeterministic (optimalPlayerPseudoPolicy hU r y),
    isConvergentHistoryPolicy_ofDeterministic r hν₀ (hU.isUnichain_deterministic _), ?_⟩, ?_⟩
  · rw [playerHistoryPseudoVar_ofDeterministic r hν₀ (hU.isUnichain_deterministic _),
      playerPseudoVar_optimalPlayerPseudoPolicy]
  · rintro _ ⟨u, hu, rfl⟩; rw [optimalPlayerPseudoVar_apply]
    exact optimalAverageCost_le_of_tendsto_historyCesaroAvg hU (fun s a ↦ (r s a - y) ^ 2) hν₀
      hu.1 (tendsto_historyCesaroAvg_pseudoVar hU.isMDPTransitionKernel hν₀ hu y)

/-- For fixed `y : ℝ`, `optimalPlayerPseudoVar hU r y` is the least player pseudo variance over
randomized stationary policies. -/
theorem isLeast_playerPseudoVar_stochastic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) :
    IsLeast {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      v = playerPseudoVar r (hU.isUnichain_stochastic hπ) y} (optimalPlayerPseudoVar hU r y) := by
  refine ⟨⟨deterministicPolicyMatrix (optimalPlayerPseudoPolicy hU r y),
    isStochasticMatrix_deterministicPolicyMatrix _,
    (playerPseudoVar_optimalPlayerPseudoPolicy hU r y).symm⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩; rw [optimalPlayerPseudoVar_apply, playerPseudoVar_apply]
  exact optimalAverageCost_le_policyAverageCost hU (fun s a ↦ (r s a - y) ^ 2) hπ

/-- For fixed `y : ℝ`, `optimalPlayerPseudoVar hU r y` is the least player pseudo variance over
deterministic stationary policies. -/
theorem isLeast_playerPseudoVar_deterministic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) :
    IsLeast {v : ℝ | ∃ d : S → A, v = playerPseudoVar r (hU.isUnichain_deterministic d) y}
      (optimalPlayerPseudoVar hU r y) := by
  refine ⟨⟨optimalPlayerPseudoPolicy hU r y,
    (playerPseudoVar_optimalPlayerPseudoPolicy hU r y).symm⟩, ?_⟩
  rintro _ ⟨d, rfl⟩; rw [optimalPlayerPseudoVar_apply, playerPseudoVar_apply]
  exact optimalAverageCost_le_policyAverageCost hU (fun s a ↦ (r s a - y) ^ 2)
    (isStochasticMatrix_deterministicPolicyMatrix d)

end SinglePlayerInnerSubproblem

section MultiPlayerInnerSubproblem

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Optimal team pseudo variance for the decoupled inner problem $\mathcal{M}(y)$ at `y`. -/
noncomputable def optimalTeamPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (y : ℝ) : ℝ :=
  ∑ i : ι, optimalPlayerPseudoVar (hU i) (r i) y

lemma optimalTeamPseudoVar_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) :
    optimalTeamPseudoVar hU r = fun y ↦ ∑ i : ι, optimalPlayerPseudoVar (hU i) (r i) y := rfl

@[simp, grind =]
lemma optimalTeamPseudoVar_apply {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (y : ℝ) :
    optimalTeamPseudoVar hU r y = ∑ i : ι, optimalPlayerPseudoVar (hU i) (r i) y := rfl

/-- **Inner decoupling:** for fixed `y : ℝ`, `optimalTeamPseudoVar hU r y`
is the least `teamHistoryPseudoVar` over convergent history-dependent joint policies. -/
theorem isLeast_teamHistoryPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) (y : ℝ) :
    IsLeast {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryPseudoVar P r ν₀ u y} (optimalTeamPseudoVar hU r y) := by
  refine ⟨⟨fun i ↦ HistoryPolicy.ofDeterministic (optimalPlayerPseudoPolicy (hU i) (r i) y),
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hν₀ i)
      ((hU i).isUnichain_deterministic _), ?_⟩, ?_⟩
  · rw [teamHistoryPseudoVar_ofDeterministic r hν₀ (fun i ↦ (hU i).isUnichain_deterministic _),
      teamPseudoVar_apply, optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (playerPseudoVar_optimalPlayerPseudoPolicy (hU i) (r i) y).symm
  · rintro _ ⟨u, hu, rfl⟩; rw [optimalTeamPseudoVar_apply, teamHistoryPseudoVar_apply]
    exact Finset.sum_le_sum fun i _ ↦
      (isLeast_playerHistoryPseudoVar (hU i) (r i) (hν₀ i) y).2 ⟨u i, hu i, rfl⟩

/-- For fixed `y : ℝ`, `optimalTeamPseudoVar hU r y` is the least `teamPseudoVar` over randomized
stationary policy profiles. -/
theorem isLeast_teamPseudoVar_stochastic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (y : ℝ) :
    IsLeast {v : ℝ | ∃ (π : ∀ i, Matrix (S i) (A i) ℝ) (hπ : ∀ i, IsStochasticMatrix (π i)),
      v = teamPseudoVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ i)) y}
      (optimalTeamPseudoVar hU r y) := by
  refine ⟨⟨fun i ↦ deterministicPolicyMatrix (optimalPlayerPseudoPolicy (hU i) (r i) y),
    fun _ ↦ isStochasticMatrix_deterministicPolicyMatrix _, ?_⟩, ?_⟩
  · rw [teamPseudoVar_apply, optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (playerPseudoVar_optimalPlayerPseudoPolicy (hU i) (r i) y).symm
  · rintro _ ⟨π, hπ, rfl⟩; rw [optimalTeamPseudoVar_apply, teamPseudoVar_apply]
    exact Finset.sum_le_sum fun i _ ↦
      (isLeast_playerPseudoVar_stochastic (hU i) (r i) y).2 ⟨π i, hπ i, rfl⟩

/-- For fixed `y : ℝ`, `optimalTeamPseudoVar hU r y` is the least `teamPseudoVar` over
deterministic stationary policy profiles. -/
theorem isLeast_teamPseudoVar_deterministic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (y : ℝ) :
    IsLeast {v : ℝ | ∃ d : ∀ i, S i → A i,
      v = teamPseudoVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) y}
      (optimalTeamPseudoVar hU r y) := by
  refine ⟨⟨fun i ↦ optimalPlayerPseudoPolicy (hU i) (r i) y, ?_⟩, ?_⟩
  · rw [teamPseudoVar_apply, optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (playerPseudoVar_optimalPlayerPseudoPolicy (hU i) (r i) y).symm
  · rintro _ ⟨d, rfl⟩; rw [optimalTeamPseudoVar_apply, teamPseudoVar_apply]
    exact Finset.sum_le_sum fun i _ ↦
      (isLeast_playerPseudoVar_deterministic (hU i) (r i) y).2 ⟨d i, rfl⟩

/-- Decoupled `sInf` identity matching `\label{eq_innerprob}`:
$\inf_u J^u_\sigma(y) = \sum_i \inf_{u_i} J^{u_i}_{\sigma,i}(y)$. -/
theorem sInf_teamHistoryPseudoVar_eq_sum_sInf_playerHistoryPseudoVar
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) (y : ℝ) :
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryPseudoVar P r ν₀ u y} =
      ∑ i : ι, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (S i) (A i),
        IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) uᵢ ∧
          v = playerHistoryPseudoVar (P i) (r i) (ν₀ i) uᵢ y} := by
  rw [(isLeast_teamHistoryPseudoVar hU r hν₀ y).csInf_eq, optimalTeamPseudoVar_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    (isLeast_playerHistoryPseudoVar (hU i) (r i) (hν₀ i) y).csInf_eq.symm
end MultiPlayerInnerSubproblem
/-! ### 2. Global Team Variance Minimum, Bilevel Equivalence, and Theorem 1 -/

section GlobalTeamVarianceDef

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Optimal team variance $J^*_\sigma$ defined as the finite minimum over stationary deterministic
policy profiles `∀ i, S i → A i`. -/
noncomputable def optimalTeamVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  Finset.univ.inf' Finset.univ_nonempty
    (fun d : ∀ i, S i → A i ↦ teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)))

lemma optimalTeamVar_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) :
    optimalTeamVar hU r = let _ : DecidableEq ι := Classical.decEq ι
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : ∀ i, S i → A i ↦ teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i))) := rfl

/-- Canonical stationary deterministic optimal policy profile $u^* \in \mathcal{U}^{\mathrm{SD}}$
attaining `optimalTeamVar hU r`. -/
noncomputable def optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) : ∀ i, S i → A i :=
  let _ : DecidableEq ι := Classical.decEq ι
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun d : ∀ i, S i → A i ↦ teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)))).choose

lemma optimalTeamPolicy_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) :
    optimalTeamPolicy hU r = let _ : DecidableEq ι := Classical.decEq ι
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun d : ∀ i, S i → A i ↦
        teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)))).choose := rfl

/-- `optimalTeamPolicy hU r` attains `optimalTeamVar hU r`. -/
@[simp, grind =]
theorem teamVar_optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    teamVar r (fun i ↦ (hU i).isUnichain_deterministic (optimalTeamPolicy hU r i)) =
      optimalTeamVar hU r := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun d : ∀ i, S i → A i ↦
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)))).choose_spec.2.symm

/-- Every stationary deterministic policy profile has `optimalTeamVar hU r ≤ teamVar r ...`. -/
theorem optimalTeamVar_le_teamVar_deterministic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    optimalTeamVar hU r ≤ teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact Finset.inf'_le
    (fun d' : ∀ i, S i → A i ↦ teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d' i)))
    (Finset.mem_univ d)

/-- `optimalTeamVar hU r` is the least `teamVar` over deterministic stationary policy profiles. -/
theorem isLeast_teamVar_deterministic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    IsLeast {v : ℝ | ∃ d : ∀ i, S i → A i,
      v = teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i))} (optimalTeamVar hU r) :=
  ⟨⟨optimalTeamPolicy hU r, (teamVar_optimalTeamPolicy hU r).symm⟩,
    fun _ ⟨d, hv⟩ ↦ hv ▸ optimalTeamVar_le_teamVar_deterministic hU r d⟩

end GlobalTeamVarianceDef

section GlobalTeamVarianceAndBilevel

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- **Key bilevel lower bound:** for every `y : ℝ`,
`optimalTeamVar hU r ≤ optimalTeamPseudoVar hU r y`. -/
theorem optimalTeamVar_le_optimalTeamPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (y : ℝ) :
    optimalTeamVar hU r ≤ optimalTeamPseudoVar hU r y := by
  let dy : ∀ i, S i → A i := fun i ↦ optimalPlayerPseudoPolicy (hU i) (r i) y
  have heq : teamPseudoVar r (fun i ↦ (hU i).isUnichain_deterministic (dy i)) y =
      optimalTeamPseudoVar hU r y := by
    rw [teamPseudoVar_apply, optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦ playerPseudoVar_optimalPlayerPseudoPolicy (hU i) (r i) y
  exact (optimalTeamVar_le_teamVar_deterministic hU r dy).trans
    ((teamVar_le_teamPseudoVar r (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (dy i))
      (fun i ↦ (hU i).isUnichain_deterministic (dy i)) y).trans_eq heq)

/-- **Global optimality over $\mathcal{U}^{\mathrm{HR}}$:** every convergent history-dependent joint
policy has `optimalTeamVar hU r ≤ teamHistoryVar P r ν₀ u`. -/
theorem optimalTeamVar_le_teamHistoryVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    optimalTeamVar hU r ≤ teamHistoryVar P r ν₀ u :=
  (optimalTeamVar_le_optimalTeamPseudoVar hU r (teamHistoryMean P r ν₀ u)).trans
    (((isLeast_teamHistoryPseudoVar hU r hν₀ (teamHistoryMean P r ν₀ u)).2
      ⟨u, hu, rfl⟩).trans_eq (teamHistoryPseudoVar_teamHistoryMean P r ν₀ u))

/-- Every randomized stationary policy profile has `optimalTeamVar hU r ≤ teamVar r ...`. -/
theorem optimalTeamVar_le_teamVar_stochastic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) :
    optimalTeamVar hU r ≤ teamVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ i)) :=
  (optimalTeamVar_le_optimalTeamPseudoVar hU r
    (teamMean r (fun i ↦ (hU i).isUnichain_stochastic (hπ i)))).trans
    (((isLeast_teamPseudoVar_stochastic hU r _).2 ⟨π, hπ, rfl⟩).trans_eq
      (teamPseudoVar_teamMean r _))

/-- At the optimal team mean `y* = teamMean r ... (optimalTeamPolicy hU r)`, the decoupled inner
optimal pseudo variance equals `optimalTeamVar hU r`. -/
theorem optimalTeamPseudoVar_teamMean_optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    optimalTeamPseudoVar hU r
      (teamMean r (fun i ↦ (hU i).isUnichain_deterministic (optimalTeamPolicy hU r i))) =
      optimalTeamVar hU r :=
  le_antisymm
    (((isLeast_teamPseudoVar_deterministic hU r _).2 ⟨optimalTeamPolicy hU r, rfl⟩).trans_eq
      ((teamPseudoVar_teamMean r _).trans (teamVar_optimalTeamPolicy hU r)))
    (optimalTeamVar_le_optimalTeamPseudoVar hU r _)

/-- `optimalTeamVar hU r` is the least element of the range of `optimalTeamPseudoVar hU r`. -/
theorem isLeast_range_optimalTeamPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    IsLeast (Set.range (optimalTeamPseudoVar hU r)) (optimalTeamVar hU r) :=
  ⟨⟨teamMean r (fun i ↦ (hU i).isUnichain_deterministic (optimalTeamPolicy hU r i)),
      optimalTeamPseudoVar_teamMean_optimalTeamPolicy hU r⟩,
    fun _ ⟨y, hy⟩ ↦ hy ▸ optimalTeamVar_le_optimalTeamPseudoVar hU r y⟩

/-- **Global minimum over $\mathcal{U}^{\mathrm{HR}}$:** `optimalTeamVar hU r`
is the least `teamHistoryVar` over convergent history-dependent joint policies, attained by
`fun i ↦ HistoryPolicy.ofDeterministic (optimalTeamPolicy hU r i)`. -/
theorem isLeast_teamHistoryVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    IsLeast {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryVar P r ν₀ u} (optimalTeamVar hU r) := by
  refine ⟨⟨fun i ↦ HistoryPolicy.ofDeterministic (optimalTeamPolicy hU r i),
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hν₀ i)
      ((hU i).isUnichain_deterministic _), ?_⟩,
    fun _ ⟨u, hu, hvu⟩ ↦ hvu ▸ optimalTeamVar_le_teamHistoryVar hU r hν₀ hu⟩
  rw [teamHistoryVar_ofDeterministic r hν₀ (fun i ↦ (hU i).isUnichain_deterministic _),
    teamVar_optimalTeamPolicy]

/-- `optimalTeamVar hU r` is the least `teamVar` over randomized stationary policy profiles. -/
theorem isLeast_teamVar_stochastic {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    IsLeast {v : ℝ | ∃ (π : ∀ i, Matrix (S i) (A i) ℝ) (hπ : ∀ i, IsStochasticMatrix (π i)),
      v = teamVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ i))} (optimalTeamVar hU r) :=
  ⟨⟨fun i ↦ deterministicPolicyMatrix (optimalTeamPolicy hU r i),
    fun _ ↦ isStochasticMatrix_deterministicPolicyMatrix _, (teamVar_optimalTeamPolicy hU r).symm⟩,
    fun _ ⟨_, hπ, hv⟩ ↦ hv ▸ optimalTeamVar_le_teamVar_stochastic hU r hπ⟩

/-- Joint bilevel minimum over `(y, u)` equals `optimalTeamVar hU r`. -/
theorem isLeast_bilevel_teamHistoryPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    IsLeast {v : ℝ | ∃ (y : ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryPseudoVar P r ν₀ u y} (optimalTeamVar hU r) := by
  let ustar : ∀ i, HistoryPolicy (S i) (A i) :=
    fun i ↦ HistoryPolicy.ofDeterministic (optimalTeamPolicy hU r i)
  have hustar : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (ustar i) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hν₀ i)
      ((hU i).isUnichain_deterministic _)
  refine ⟨⟨teamHistoryMean P r ν₀ ustar, ustar, hustar, ?_⟩, fun _ ⟨y, u, hu, hvu⟩ ↦
    hvu ▸ (optimalTeamVar_le_teamHistoryVar hU r hν₀ hu).trans
      (teamHistoryVar_le_teamHistoryPseudoVar (fun i ↦ (hU i).isMDPTransitionKernel) hν₀ hu y)⟩
  rw [teamHistoryPseudoVar_teamHistoryMean,
    teamHistoryVar_ofDeterministic r hν₀ (fun i ↦ (hU i).isUnichain_deterministic _),
    teamVar_optimalTeamPolicy]

/-- **Theorem 1:** bilevel equivalence with decoupled
history-dependent inner subproblems $\mathcal{M}_i(y)$. -/
theorem sInf_teamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryVar P r ν₀ u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (S i) (A i),
        IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) uᵢ ∧
          v = playerHistoryPseudoVar (P i) (r i) (ν₀ i) uᵢ y}) := by
  have hfun : (fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (S i) (A i),
      IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) uᵢ ∧
        v = playerHistoryPseudoVar (P i) (r i) (ν₀ i) uᵢ y}) = optimalTeamPseudoVar hU r := by
    funext y; rw [optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (isLeast_playerHistoryPseudoVar (hU i) (r i) (hν₀ i) y).csInf_eq
  rw [(isLeast_teamHistoryVar hU r hν₀).csInf_eq, hfun,
    (isLeast_range_optimalTeamPseudoVar hU r).csInf_eq]

/-- **Bilevel equivalence over stationary deterministic inner policies:** $\inf_{u \in
\mathcal{U}^{\mathrm{HR}}} J^u_\sigma =
\inf_{y \in \mathbb{R}} \sum_i \inf_{d_i \in \mathcal{U}^{\mathrm{SD}}_i} J^{d_i}_{\sigma, i}(y)$.
-/
theorem sInf_teamHistoryVar_eq_sInf_sum_sInf_playerPseudoVar_deterministic
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryVar P r ν₀ u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ dᵢ : S i → A i,
        v = playerPseudoVar (r i) ((hU i).isUnichain_deterministic dᵢ) y}) := by
  have hfun : (fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ dᵢ : S i → A i,
      v = playerPseudoVar (r i) ((hU i).isUnichain_deterministic dᵢ) y}) =
      optimalTeamPseudoVar hU r := by
    funext y; rw [optimalTeamPseudoVar_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (isLeast_playerPseudoVar_deterministic (hU i) (r i) y).csInf_eq
  rw [(isLeast_teamHistoryVar hU r hν₀).csInf_eq, hfun,
    (isLeast_range_optimalTeamPseudoVar hU r).csInf_eq]

/-- **Bilevel min-min interchange:**
$\inf_{y \in \mathbb{R}} \inf_{u \in \mathcal{U}^{\mathrm{HR}}} J^u_\sigma(y) =
  \inf_{u \in \mathcal{U}^{\mathrm{HR}}} \inf_{y \in \mathbb{R}} J^u_\sigma(y)$. -/
theorem sInf_min_interchange_teamHistoryPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    sInf (Set.range fun y : ℝ ↦ sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryPseudoVar P r ν₀ u y}) =
      sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
          v = sInf (Set.range (teamHistoryPseudoVar P r ν₀ u))} := by
  have hlhs : (fun y : ℝ ↦ sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryPseudoVar P r ν₀ u y}) = optimalTeamPseudoVar hU r :=
    funext fun y ↦ (isLeast_teamHistoryPseudoVar hU r hν₀ y).csInf_eq
  have hrhs : {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = sInf (Set.range (teamHistoryPseudoVar P r ν₀ u))} =
      {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
          v = teamHistoryVar P r ν₀ u} := by
    ext v; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
    · exact (isLeast_range_teamHistoryPseudoVar
        (fun i ↦ (hU i).isMDPTransitionKernel) hν₀ hu).csInf_eq
    · exact ((isLeast_range_teamHistoryPseudoVar
        (fun i ↦ (hU i).isMDPTransitionKernel) hν₀ hu).csInf_eq).symm
  rw [hlhs, hrhs, (isLeast_range_optimalTeamPseudoVar hU r).csInf_eq,
    (isLeast_teamHistoryVar hU r hν₀).csInf_eq]

/-- **Theorem 1 under ergodic MDPs:** bilevel equivalence stated directly under `∀ i,
IsErgodicMDP (P i)` on
nonempty state spaces. -/
theorem bilevel_teamHistoryVar_eq_of_isErgodicMDP [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    let hU := fun i ↦ (hE i).isUnichainMDP
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryVar P r ν₀ u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (S i) (A i),
        IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) uᵢ ∧
          v = playerHistoryPseudoVar (P i) (r i) (ν₀ i) uᵢ y}) ∧
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        v = teamHistoryVar P r ν₀ u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ dᵢ : S i → A i,
        v = playerPseudoVar (r i) ((hU i).isUnichain_deterministic dᵢ) y}) :=
  ⟨sInf_teamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar (fun i ↦ (hE i).isUnichainMDP) r hν₀,
    sInf_teamHistoryVar_eq_sInf_sum_sInf_playerPseudoVar_deterministic
      (fun i ↦ (hE i).isUnichainMDP) r hν₀⟩
end GlobalTeamVarianceAndBilevel
/-! ### 3. Nash Equilibrium Predicates and Theorem 2 -/

section TeamNashEquilibrium

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Stationary pure Nash equilibrium predicate: no player `i` can strictly reduce `teamVar` by a
unilateral deterministic deviation `d'` agreeing with `d` on all `j ≠ i`. -/
def IsPureStationaryTeamNashEq {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) : Prop :=
  ∀ (i : ι) (d' : ∀ j, S j → A j), (∀ j, j ≠ i → d' j = d j) →
    teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d j)) ≤
      teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d' j))

lemma isPureStationaryTeamNashEq_def {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsPureStationaryTeamNashEq hU r d = (∀ (i : ι) (d' : ∀ j, S j → A j),
      (∀ j, j ≠ i → d' j = d j) → teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d j)) ≤
        teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d' j))) := rfl

@[simp, grind =]
lemma isPureStationaryTeamNashEq_iff {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsPureStationaryTeamNashEq hU r d ↔ ∀ (i : ι) (d' : ∀ j, S j → A j),
      (∀ j, j ≠ i → d' j = d j) → teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d j)) ≤
        teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d' j)) := Iff.rfl

/-- Characterization of `IsPureStationaryTeamNashEq` using `Function.update`. -/
theorem isPureStationaryTeamNashEq_iff_update [DecidableEq ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i) :
    IsPureStationaryTeamNashEq hU r d ↔ ∀ (i : ι) (dᵢ' : S i → A i),
      teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d j)) ≤
        teamVar r (fun j ↦ (hU j).isUnichain_deterministic (Function.update d i dᵢ' j)) := by
  refine ⟨fun h i dᵢ' ↦ h i (Function.update d i dᵢ') fun j hj ↦
    Function.update_of_ne hj dᵢ' d, fun h i d' hd' ↦ ?_⟩
  have heq : d' = Function.update d i (d' i) := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hd' j hj]
  simpa only [← heq] using h i (d' i)

/-- Stationary mixed Nash equilibrium predicate: no player `i` can strictly reduce `teamVar` by a
unilateral stochastic deviation `π'` agreeing with `π` on all `j ≠ i`. -/
def IsMixedStationaryTeamNashEq {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) : Prop :=
  ∀ (i : ι) (π' : ∀ j, Matrix (S j) (A j) ℝ) (hπ' : ∀ j, IsStochasticMatrix (π' j)),
    (∀ j, j ≠ i → π' j = π j) → teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ j)) ≤
      teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ' j))

lemma isMixedStationaryTeamNashEq_def {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) :
    IsMixedStationaryTeamNashEq hU r hπ = (∀ (i : ι) (π' : ∀ j, Matrix (S j) (A j) ℝ)
      (hπ' : ∀ j, IsStochasticMatrix (π' j)), (∀ j, j ≠ i → π' j = π j) →
        teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ j)) ≤
          teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ' j))) := rfl

@[simp, grind =]
lemma isMixedStationaryTeamNashEq_iff {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) :
    IsMixedStationaryTeamNashEq hU r hπ ↔ ∀ (i : ι) (π' : ∀ j, Matrix (S j) (A j) ℝ)
      (hπ' : ∀ j, IsStochasticMatrix (π' j)), (∀ j, j ≠ i → π' j = π j) →
        teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ j)) ≤
          teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ' j)) := Iff.rfl

private lemma teamVar_congr_pi {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π₁ π₂ : ∀ i, Matrix (S i) (A i) ℝ} (h : π₁ = π₂)
    (hP₁ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π₁ i)).IsUnichain)
    (hP₂ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π₂ i)).IsUnichain) :
    teamVar r hP₁ = teamVar r hP₂ := by subst h; rfl

/-- Characterization of `IsMixedStationaryTeamNashEq` using `Function.update`. -/
theorem isMixedStationaryTeamNashEq_iff_update [DecidableEq ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) :
    IsMixedStationaryTeamNashEq hU r hπ ↔
      ∀ (i : ι) (πᵢ' : Matrix (S i) (A i) ℝ) (hπᵢ' : IsStochasticMatrix πᵢ'),
        teamVar r (fun j ↦ (hU j).isUnichain_stochastic (hπ j)) ≤
          teamVar r (fun j ↦ (hU j).isUnichain_stochastic (π := Function.update π i πᵢ' j) (by
            by_cases hj : j = i
            · subst hj; simpa using hπᵢ'
            · simpa [hj] using hπ j)) := by
  refine ⟨fun h i πᵢ' hπᵢ' ↦ h i (Function.update π i πᵢ') (fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hπᵢ'
    · simpa [hj] using hπ j) fun j hj ↦ Function.update_of_ne hj πᵢ' π, fun h i π' hπ' hne ↦ ?_⟩
  have heq : Function.update π i (π' i) = π' := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hne j hj]
  exact (h i (π' i) (hπ' i)).trans_eq (teamVar_congr_pi r heq _ _)

/-- History-dependent Nash equilibrium predicate: `u` is convergent and no player `i` can strictly
reduce `teamHistoryVar` by a unilateral convergent deviation `u'` agreeing with `u` on `j ≠ i`. -/
def IsHistoryTeamNashEq (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) : Prop :=
  (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
    ∀ (i : ι) (u' : ∀ j, HistoryPolicy (S j) (A j)),
      (∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j) (u' j)) →
      (∀ j, j ≠ i → u' j = u j) → teamHistoryVar P r ν₀ u ≤ teamHistoryVar P r ν₀ u'

lemma isHistoryTeamNashEq_def (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    IsHistoryTeamNashEq P r ν₀ u =
      ((∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        ∀ (i : ι) (u' : ∀ j, HistoryPolicy (S j) (A j)),
          (∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j) (u' j)) →
          (∀ j, j ≠ i → u' j = u j) → teamHistoryVar P r ν₀ u ≤ teamHistoryVar P r ν₀ u') := rfl

@[simp, grind =]
lemma isHistoryTeamNashEq_iff (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    IsHistoryTeamNashEq P r ν₀ u ↔
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        ∀ (i : ι) (u' : ∀ j, HistoryPolicy (S j) (A j)),
          (∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j) (u' j)) →
          (∀ j, j ≠ i → u' j = u j) → teamHistoryVar P r ν₀ u ≤ teamHistoryVar P r ν₀ u' := Iff.rfl

/-- Characterization of `IsHistoryTeamNashEq` using `Function.update`. -/
theorem isHistoryTeamNashEq_iff_update [DecidableEq ι] (P : ∀ i, S i → A i → S i → ℝ)
    (r : ∀ i, S i → A i → ℝ) (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    IsHistoryTeamNashEq P r ν₀ u ↔
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) ∧
        ∀ (i : ι) (uᵢ' : HistoryPolicy (S i) (A i)),
          IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) uᵢ' →
          teamHistoryVar P r ν₀ u ≤ teamHistoryVar P r ν₀ (Function.update u i uᵢ') := by
  refine and_congr_right fun hu ↦ ⟨fun h i uᵢ' huᵢ' ↦ ?_, fun h i u' hu' hne ↦ ?_⟩
  · refine h i (Function.update u i uᵢ') (fun j ↦ ?_) fun j hj ↦ Function.update_of_ne hj uᵢ' u
    by_cases hj : j = i
    · subst hj; simpa using huᵢ'
    · simpa [hj] using hu j
  · have heq : u' = Function.update u i (u' i) := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hne j hj]
    rw [heq]; exact h i (u' i) (hu' i)

end TeamNashEquilibrium

section PureNashOptimal

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- `optimalTeamPolicy hU r` is a stationary pure Nash equilibrium. -/
theorem isPureStationaryTeamNashEq_optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    IsPureStationaryTeamNashEq hU r (optimalTeamPolicy hU r) := fun i d' _ ↦ by
  rw [teamVar_optimalTeamPolicy]; exact optimalTeamVar_le_teamVar_deterministic hU r d'
end PureNashOptimal

section TheoremTwo

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- `optimalTeamPolicy hU r` is a history-dependent Nash equilibrium over
$\mathcal{U}^{\mathrm{HR}}$. -/
theorem isHistoryTeamNashEq_optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    IsHistoryTeamNashEq P r ν₀
      (fun i ↦ HistoryPolicy.ofDeterministic (optimalTeamPolicy hU r i)) := by
  refine ⟨fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hν₀ i)
    ((hU i).isUnichain_deterministic _), fun i u' hu' _ ↦ ?_⟩
  rw [teamHistoryVar_ofDeterministic r hν₀ (fun i ↦ (hU i).isUnichain_deterministic _),
    teamVar_optimalTeamPolicy]
  exact optimalTeamVar_le_teamHistoryVar hU r hν₀ hu'

/-- `optimalTeamPolicy hU r` is a stationary mixed Nash equilibrium. -/
theorem isMixedStationaryTeamNashEq_optimalTeamPolicy {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) :
    IsMixedStationaryTeamNashEq hU r
      (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (optimalTeamPolicy hU r i)) := by
  intro i π' hπ' _
  change teamVar r (fun j ↦ (hU j).isUnichain_deterministic (optimalTeamPolicy hU r j)) ≤ _
  rw [teamVar_optimalTeamPolicy]; exact optimalTeamVar_le_teamVar_stochastic hU r hπ'

/-- **Theorem 2 (`\label{theorem2}`, unichain MDP form):** there exists a stationary deterministic
policy profile `d*` attaining $J^*_\sigma$ over $\mathcal{U}^{\mathrm{HR}}$ that is
simultaneously a stationary pure, stationary mixed, and history-dependent Nash equilibrium. -/
theorem exists_stationaryDeterministic_optimal_and_pureNashEq_unichain
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    ∃ d : ∀ i, S i → A i,
      (∀ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) →
          teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) ≤
            teamHistoryVar P r ν₀ u) ∧
      IsPureStationaryTeamNashEq hU r d ∧
      IsMixedStationaryTeamNashEq hU r
        (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i)) ∧
      IsHistoryTeamNashEq P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) :=
  ⟨optimalTeamPolicy hU r,
    fun u hu ↦ by
      rw [teamHistoryVar_ofDeterministic r hν₀ (fun i ↦ (hU i).isUnichain_deterministic _),
        teamVar_optimalTeamPolicy]
      exact optimalTeamVar_le_teamHistoryVar hU r hν₀ hu,
    isPureStationaryTeamNashEq_optimalTeamPolicy hU r,
    isMixedStationaryTeamNashEq_optimalTeamPolicy hU r,
    isHistoryTeamNashEq_optimalTeamPolicy hU r hν₀⟩

/-- **Theorem 2 (`\label{theorem2}`, ergodic MDP form):** under `∀ i, IsErgodicMDP (P i)`, there
exists a stationary deterministic policy profile `d*` attaining $J^*_\sigma$ over
$\mathcal{U}^{\mathrm{HR}}$ that is simultaneously a stationary pure, stationary mixed, and
history-dependent Nash equilibrium. -/
theorem exists_stationaryDeterministic_optimal_and_pureNashEq [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) :
    let hU := fun i ↦ (hE i).isUnichainMDP
    ∃ d : ∀ i, S i → A i,
      (∀ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) →
          teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) ≤
            teamHistoryVar P r ν₀ u) ∧
      IsPureStationaryTeamNashEq hU r d ∧
      IsMixedStationaryTeamNashEq hU r
        (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i)) ∧
      IsHistoryTeamNashEq P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) :=
  exists_stationaryDeterministic_optimal_and_pureNashEq_unichain
    (fun i ↦ (hE i).isUnichainMDP) r hν₀
/-- **Theorem 1 on the coupled joint stochastic game:**
for any joint initial state distribution `ν`, minimizing `jointTeamHistoryVar P r ν` over
decentralized local-history policies equals the decoupled bilevel infimum. -/
theorem sInf_jointTeamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar [DecidableEq ι]
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) :
    sInf {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) ∧
        v = jointTeamHistoryVar P r ν u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : ι, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (S i) (A i),
        IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) uᵢ ∧
          v = playerHistoryPseudoVar (P i) (r i) (marginalStateDist ν i) uᵢ y}) := by
  have hset : {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
      (∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) ∧
        v = jointTeamHistoryVar P r ν u} =
      {v : ℝ | ∃ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) ∧
          v = teamHistoryVar P r (marginalStateDist ν) u} := by
    ext v; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
    · exact jointTeamHistoryVar_eq_teamHistoryVar (fun i ↦ (hU i).isMDPTransitionKernel) hν hu
    · exact (jointTeamHistoryVar_eq_teamHistoryVar
        (fun i ↦ (hU i).isMDPTransitionKernel) hν hu).symm
  rw [hset]
  exact sInf_teamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar hU r
    (fun i ↦ isProbDist_marginalStateDist hν i)

/-- **Theorem 2 on the coupled joint stochastic game:** under
`∀ i, IsErgodicMDP (P i)` and any joint initial state distribution `ν`, there exists a stationary
deterministic policy profile `d*` attaining the minimal `jointTeamHistoryVar` over all convergent
local-history policies that is simultaneously a stationary pure Nash equilibrium. -/
theorem exists_stationaryDeterministic_optimal_jointTeamHistoryVar [DecidableEq ι]
    [∀ i, Nonempty (S i)] {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i))
    (r : ∀ i, S i → A i → ℝ) {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) :
    let hU := fun i ↦ (hE i).isUnichainMDP
    ∃ d : ∀ i, S i → A i,
      (∀ u : ∀ i, HistoryPolicy (S i) (A i),
        (∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) →
          jointTeamHistoryVar P r ν (fun i ↦ HistoryPolicy.ofDeterministic (d i)) ≤
            jointTeamHistoryVar P r ν u) ∧
      IsPureStationaryTeamNashEq hU r d ∧
      IsMixedStationaryTeamNashEq hU r
        (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i)) ∧
      IsHistoryTeamNashEq P r (marginalStateDist ν)
        (fun i ↦ HistoryPolicy.ofDeterministic (d i)) := by
  let hU := fun i ↦ (hE i).isUnichainMDP
  have hP := fun i ↦ (hU i).isMDPTransitionKernel
  have hνm := fun i ↦ isProbDist_marginalStateDist hν i
  obtain ⟨d, hopt, hpure, hmix, hhist⟩ :=
    exists_stationaryDeterministic_optimal_and_pureNashEq hE r hνm
  refine ⟨d, fun u hu ↦ ?_, hpure, hmix, hhist⟩
  have hd : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofDeterministic (d i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hνm i)
      ((hU i).isUnichain_deterministic (d i))
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hd,
    jointTeamHistoryVar_eq_teamHistoryVar hP hν hu]
  exact hopt u hu

end TheoremTwo

end Papers.arxiv_2507_22335
