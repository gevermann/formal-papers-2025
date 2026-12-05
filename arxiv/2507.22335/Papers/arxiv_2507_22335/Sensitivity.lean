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

public import Papers.arxiv_2507_22335.BilevelEquilibrium
public import Papers.arxiv_2507_22335.PerformancePotential

/-!
# Team Variance Difference Formulas, Decentralized Descent, and Necessary Optimality

Team variance performance difference formulas, decentralized inner-subproblem improvement,
elementwise sensitivity descent, and necessary optimality conditions for Li Xia's preprint *Team
Variance Optimization of $n$-Player Stochastic Games with Separately Controlled Chains*
(`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Team variance difference formulas**: local sensitivity vectors
   `playerTeamAdvantage` and `teamDetAdvantage`, general-$y$ difference expansions, and exact team
   variance difference formulas for stationary randomized, stationary deterministic, unilateral
   update, embedded `teamHistoryVar`, and coupled joint-chain `jointTeamHistoryVar` profiles.
2. **Decentralized improvement and necessary optimality**:
   inner pseudo-variance improvement monotonicity (Remark 1), elementwise sensitivity descent (both
   joint and single-player `Function.update` forms), and elementwise necessary conditions for
   stationary pure Nash equilibria and optimal policies over deterministic, history-dependent, and
   coupled joint game objectives.

## Main declarations

* `playerTeamAdvantage`, `teamDetAdvantage`, `teamVar_sub_eq_sum_playerPseudoVar_sub`,
  `teamVar_sub_eq_sum_dotProduct_general`, `teamVar_deterministic_sub_general`,
  `teamVar_sub_eq_sum_playerPseudoVar_teamMean`, `teamVar_sub_teamVar`,
  `teamVar_deterministic_sub`, `teamVar_update_deterministic_sub`,
  `teamHistoryVar_ofStationary_sub`, `teamHistoryVar_ofDeterministic_sub`,
  `jointTeamHistoryVar_ofDeterministic_sub`.
* `teamVar_le_of_playerPseudoVar_le`, `teamVar_lt_of_playerPseudoVar_lt`,
  `teamVar_deterministic_le_of_playerPseudoVar_le`,
  `teamVar_deterministic_lt_of_playerPseudoVar_lt`.
* `teamVar_le_of_elementwise_nonpos`, `teamVar_lt_of_elementwise_neg`,
  `teamVar_update_le_of_elementwise_nonpos`, `teamVar_update_lt_of_elementwise_neg`.
* `teamDetAdvantage_nonneg_of_isPureStationaryTeamNashEq`,
  `necessary_condition_of_isPureStationaryTeamNashEq`,
  `necessary_optimality_condition_deterministic`, `necessary_optimality_condition_history`,
  `necessary_optimality_condition_jointHistory`,
  `necessary_optimality_condition_optimalTeamPolicy`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}` (lines 704–802):
* General-$y$ expansion and `\label{eq_diffvar}`: `playerTeamAdvantage`, `teamDetAdvantage`,
  `teamVar_sub_eq_sum_playerPseudoVar_sub`, `teamVar_sub_eq_sum_dotProduct_general`,
  `teamVar_deterministic_sub_general`, `teamVar_sub_teamVar`, `teamVar_deterministic_sub`,
  `teamVar_update_deterministic_sub`, `teamHistoryVar_ofStationary_sub`,
  `teamHistoryVar_ofDeterministic_sub`, `jointTeamHistoryVar_ofDeterministic_sub`.
* Remark 1 (lines 756–765): `teamVar_le_of_playerPseudoVar_le`, `teamVar_lt_of_playerPseudoVar_lt`,
  `teamVar_deterministic_le_of_playerPseudoVar_le`,
  `teamVar_deterministic_lt_of_playerPseudoVar_lt`.
* `\label{theorem3}`: `teamVar_le_of_elementwise_nonpos`, `teamVar_lt_of_elementwise_neg`,
  `teamVar_update_le_of_elementwise_nonpos`, `teamVar_update_lt_of_elementwise_neg`.
* `\label{theorem4}`: `teamDetAdvantage_nonneg_of_isPureStationaryTeamNashEq`,
  `necessary_condition_of_isPureStationaryTeamNashEq`,
  `necessary_optimality_condition_deterministic`, `necessary_optimality_condition_history`,
  `necessary_optimality_condition_jointHistory`,
  `necessary_optimality_condition_optimalTeamPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Finset Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Local Advantage Vectors and Team Variance Difference Formulas -/

section TeamVarianceDifference

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Player `i`'s local team-variance sensitivity / advantage vector from baseline profile `π` to
perturbed local randomized policy `πᵢ'` evaluated at `y = teamMean r hPπ`. -/
noncomputable def playerTeamAdvantage {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (i : ι) (πᵢ' : Matrix (S i) (A i) ℝ) : S i → ℝ :=
  (mdpPolicyTransitionMatrix (P i) πᵢ' - mdpPolicyTransitionMatrix (P i) (π i)) *ᵥ
      teamPlayerPotential r hPπ i +
    mdpPolicyCost (fun s a ↦ (r i s a - teamMean r hPπ) ^ 2) πᵢ' -
    mdpPolicyCost (fun s a ↦ (r i s a - teamMean r hPπ) ^ 2) (π i)

lemma playerTeamAdvantage_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (i : ι) (πᵢ' : Matrix (S i) (A i) ℝ) :
    playerTeamAdvantage r hPπ i πᵢ' =
      (mdpPolicyTransitionMatrix (P i) πᵢ' - mdpPolicyTransitionMatrix (P i) (π i)) *ᵥ
          teamPlayerPotential r hPπ i +
        mdpPolicyCost (fun s a ↦ (r i s a - teamMean r hPπ) ^ 2) πᵢ' -
        mdpPolicyCost (fun s a ↦ (r i s a - teamMean r hPπ) ^ 2) (π i) := by rfl

@[simp, grind =]
lemma playerTeamAdvantage_apply {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (i : ι) (πᵢ' : Matrix (S i) (A i) ℝ) (s : S i) :
    playerTeamAdvantage r hPπ i πᵢ' s =
      ((mdpPolicyTransitionMatrix (P i) πᵢ' - mdpPolicyTransitionMatrix (P i) (π i)) *ᵥ
          teamPlayerPotential r hPπ i) s +
        mdpPolicyCost (fun s' a ↦ (r i s' a - teamMean r hPπ) ^ 2) πᵢ' s -
        mdpPolicyCost (fun s' a ↦ (r i s' a - teamMean r hPπ) ^ 2) (π i) s := by rfl

@[simp]
lemma playerTeamAdvantage_self {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) :
    playerTeamAdvantage r hPπ i (π i) = 0 := by
  ext s; simp

/-- Player `i`'s deterministic local team-variance sensitivity vector from baseline profile `d` to
perturbed local decision rule `dᵢ'` evaluated at `y = teamMean r hPd`. -/
noncomputable def teamDetAdvantage {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) : S i → ℝ :=
  (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') -
      mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
      teamPlayerPotential r hPd i +
    (fun s ↦ (r i s (dᵢ' s) - teamMean r hPd) ^ 2) -
    (fun s ↦ (r i s (d i s) - teamMean r hPd) ^ 2)

lemma teamDetAdvantage_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) :
    teamDetAdvantage r hPd i dᵢ' =
      (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') -
          mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
          teamPlayerPotential r hPd i +
        (fun s ↦ (r i s (dᵢ' s) - teamMean r hPd) ^ 2) -
        (fun s ↦ (r i s (d i s) - teamMean r hPd) ^ 2) := by rfl

@[simp, grind =]
lemma teamDetAdvantage_apply {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    teamDetAdvantage r hPd i dᵢ' s =
      ((mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') -
          mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
          teamPlayerPotential r hPd i) s +
        (r i s (dᵢ' s) - teamMean r hPd) ^ 2 -
        (r i s (d i s) - teamMean r hPd) ^ 2 := by rfl

@[simp]
lemma teamDetAdvantage_self {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) : teamDetAdvantage r hPd i (d i) = 0 := by
  ext s; simp

/-- Identification of `teamDetAdvantage` with `playerTeamAdvantage` on
`deterministicPolicyMatrix dᵢ'`. -/
theorem teamDetAdvantage_eq_playerTeamAdvantage {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) :
    teamDetAdvantage r hPd i dᵢ' =
      playerTeamAdvantage r hPd i (deterministicPolicyMatrix dᵢ') := by
  ext s
  simp only [teamDetAdvantage_apply, playerTeamAdvantage_apply,
    mdpPolicyCost_deterministicPolicyMatrix]

/-- Inner pseudo-variance change at `y = teamMean r hPπ` equals the stationary expectation of
`playerTeamAdvantage`. -/
theorem playerPseudoVar_teamMean_sub_eq_dotProduct {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (i : ι) {πᵢ' : Matrix (S i) (A i) ℝ}
    (hPπᵢ' : (mdpPolicyTransitionMatrix (P i) πᵢ').IsUnichain) :
    playerPseudoVar (r i) hPπᵢ' (teamMean r hPπ) -
        playerPseudoVar (r i) (hPπ i) (teamMean r hPπ) =
      policyStationary hPπᵢ' ⬝ᵥ playerTeamAdvantage r hPπ i πᵢ' := by
  rw [playerPseudoVar_sub_playerPseudoVar (r i) (hPπ i) hPπᵢ' (teamMean r hPπ),
    playerTeamAdvantage_def, teamPlayerPotential_def]

/-- Deterministic inner pseudo-variance change at `y = teamMean r hPd` equals the stationary
expectation of `teamDetAdvantage`. -/
theorem playerPseudoVar_teamMean_deterministic_sub_eq_dotProduct
    {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) {dᵢ' : S i → A i}
    (hPdᵢ' : (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ')).IsUnichain) :
    playerPseudoVar (r i) hPdᵢ' (teamMean r hPd) -
        playerPseudoVar (r i) (hPd i) (teamMean r hPd) =
      policyStationary hPdᵢ' ⬝ᵥ teamDetAdvantage r hPd i dᵢ' := by
  rw [teamDetAdvantage_eq_playerTeamAdvantage,
    ← playerPseudoVar_teamMean_sub_eq_dotProduct r hPd i hPdᵢ']

/-- **General-$y$ team variance difference identity (decoupled sum form):** for any scalar `y`,
$J^{u'}_\sigma - J^u_\sigma = \sum_i [J^{u'_i}_{\sigma,i}(y) - J^{u_i}_{\sigma,i}(y) -
(y - \mu^{u'})^2 + (y - \mu^u)^2]$. -/
theorem teamVar_sub_eq_sum_playerPseudoVar_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain) (y : ℝ) :
    teamVar r hPπ' - teamVar r hPπ =
      ∑ i : ι, (playerPseudoVar (r i) (hPπ' i) y - playerPseudoVar (r i) (hPπ i) y -
        (y - teamMean r hPπ') ^ 2 + (y - teamMean r hPπ) ^ 2) := by
  rw [teamVar_eq_sum_pseudoVar_sub r hπ' hPπ' y, teamVar_eq_sum_pseudoVar_sub r hπ hPπ y,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **General-$y$ team variance sensitivity expansion (randomized stationary policies):** combines
the decoupled general-$y$ difference with each player's performance difference formula. -/
theorem teamVar_sub_eq_sum_dotProduct_general [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain) (y : ℝ) :
    teamVar r hPπ' - teamVar r hPπ =
      ∑ i : ι, (policyStationary (hPπ' i) ⬝ᵥ
        ((mdpPolicyTransitionMatrix (P i) (π' i) - mdpPolicyTransitionMatrix (P i) (π i)) *ᵥ
            playerPseudoPotential (r i) (hPπ i) y +
          mdpPolicyCost (fun s a ↦ (r i s a - y) ^ 2) (π' i) -
          mdpPolicyCost (fun s a ↦ (r i s a - y) ^ 2) (π i)) -
        (y - teamMean r hPπ') ^ 2 + (y - teamMean r hPπ) ^ 2) := by
  rw [teamVar_sub_eq_sum_playerPseudoVar_sub r hπ hπ' hPπ hPπ' y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [playerPseudoVar_sub_playerPseudoVar (r i) (hPπ i) (hPπ' i) y]

/-- **General-$y$ team variance sensitivity expansion (deterministic stationary policies):**
matches the intermediate display prior to `\label{eq_diffvar}`. -/
theorem teamVar_deterministic_sub_general [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain)
    (y : ℝ) :
    teamVar r hPd' - teamVar r hPd =
      ∑ i : ι, (policyStationary (hPd' i) ⬝ᵥ
        ((mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i)) -
            mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
            playerPseudoPotential (r i) (hPd i) y +
          (fun s ↦ (r i s (d' i s) - y) ^ 2) -
          (fun s ↦ (r i s (d i s) - y) ^ 2)) -
        (y - teamMean r hPd') ^ 2 + (y - teamMean r hPd) ^ 2) := by
  rw [teamVar_sub_eq_sum_playerPseudoVar_sub r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d' i)) hPd hPd' y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [playerPseudoVar_deterministic_sub (r i) (hPd i) (hPd' i) y]

/-- Specialization of `teamVar_sub_eq_sum_playerPseudoVar_sub` at `y = teamMean r hPπ`. -/
theorem teamVar_sub_eq_sum_playerPseudoVar_teamMean [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain) :
    teamVar r hPπ' - teamVar r hPπ =
      (∑ i : ι, (playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) -
        playerPseudoVar (r i) (hPπ i) (teamMean r hPπ))) -
        (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by
  rw [teamVar_sub_eq_sum_playerPseudoVar_sub r hπ hπ' hPπ hPπ' (teamMean r hPπ)]
  have hterm (i : ι) :
      playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) -
        playerPseudoVar (r i) (hPπ i) (teamMean r hPπ) -
        (teamMean r hPπ - teamMean r hPπ') ^ 2 +
        (teamMean r hPπ - teamMean r hPπ) ^ 2 =
      (playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) -
        playerPseudoVar (r i) (hPπ i) (teamMean r hPπ)) -
        (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Team variance difference formula (`\label{eq_diffvar}`, randomized stationary policies):**
$J^{\pi'}_\sigma - J^\pi_\sigma = \sum_i \bm{\pi}_i^{\pi'_i} \Delta_i(\pi'_i) -
n(\mu^{\pi'} - \mu^\pi)^2$. -/
theorem teamVar_sub_teamVar [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain) :
    teamVar r hPπ' - teamVar r hPπ =
      (∑ i : ι, policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i)) -
        (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by
  rw [teamVar_sub_eq_sum_playerPseudoVar_teamMean r hπ hπ' hPπ hPπ']
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    playerPseudoVar_teamMean_sub_eq_dotProduct r hPπ i (hPπ' i)

/-- **Team variance difference formula (`\label{eq_diffvar}`, deterministic stationary policies):**
$J^{d'}_\sigma - J^d_\sigma = \sum_i \bm{\pi}_i^{d'_i}[(P_i^{d'_i} - P_i^{d_i})\bm{g}_i^{d_i} +
(r_i^{d'_i} - \mu^d\bm{1})^2_\odot - (r_i^{d_i} - \mu^d\bm{1})^2_\odot] -
n(\mu^{d'} - \mu^d)^2$. -/
theorem teamVar_deterministic_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain) :
    teamVar r hPd' - teamVar r hPd =
      (∑ i : ι, policyStationary (hPd' i) ⬝ᵥ teamDetAdvantage r hPd i (d' i)) -
        (Fintype.card ι : ℝ) * (teamMean r hPd' - teamMean r hPd) ^ 2 := by
  rw [teamVar_sub_teamVar r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d' i)) hPd hPd']
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [teamDetAdvantage_eq_playerTeamAdvantage]

/-- **Unilateral team variance difference formula:** when only player `i`
deviates from `d i` to `dᵢ'`, all `j ≠ i` advantage terms vanish and only player `i`'s local
sensitivity term remains. -/
theorem teamVar_update_deterministic_sub [DecidableEq ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) (i : ι) (dᵢ' : S i → A i) :
    let hPd := fun j ↦ (hU j).isUnichain_deterministic (d j)
    let hPd' := fun j ↦ (hU j).isUnichain_deterministic (Function.update d i dᵢ' j)
    teamVar r hPd' - teamVar r hPd =
      policyStationary ((hU i).isUnichain_deterministic dᵢ') ⬝ᵥ
          teamDetAdvantage r hPd i dᵢ' -
        (Fintype.card ι : ℝ) * (teamMean r hPd' - teamMean r hPd) ^ 2 := by
  have : Nonempty ι := ⟨i⟩
  intro hPd hPd'
  rw [teamVar_deterministic_sub r hPd hPd']
  congr 1
  rw [Finset.sum_eq_single i]
  · congr! 3 <;> exact Function.update_self i dᵢ' d
  · intro j _ hj
    have hupd_j : Function.update d i dᵢ' j = d j := Function.update_of_ne hj dᵢ' d
    simp only [hupd_j, teamDetAdvantage_self, dotProduct_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Embedded history-dependent team variance difference formula for
unichain randomized stationary profiles. -/
theorem teamHistoryVar_ofStationary_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i))
    {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain) :
    teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofStationary (π' i)) -
        teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofStationary (π i)) =
      (∑ i : ι, policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i)) -
        (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by
  rw [teamHistoryVar_ofStationary r hν₀ hPπ', teamHistoryVar_ofStationary r hν₀ hPπ,
    teamVar_sub_teamVar r hπ hπ' hPπ hPπ']

/-- Embedded history-dependent team variance difference formula for
unichain deterministic stationary profiles. -/
theorem teamHistoryVar_ofDeterministic_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i))
    {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain) :
    teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d' i)) -
        teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) =
      (∑ i : ι, policyStationary (hPd' i) ⬝ᵥ teamDetAdvantage r hPd i (d' i)) -
        (Fintype.card ι : ℝ) * (teamMean r hPd' - teamMean r hPd) ^ 2 := by
  rw [teamHistoryVar_ofDeterministic r hν₀ hPd', teamHistoryVar_ofDeterministic r hν₀ hPd,
    teamVar_deterministic_sub r hPd hPd']

/-- Coupled joint-chain team variance difference formula on
`jointTeamHistoryVar` for any joint initial distribution `ν`. -/
theorem jointTeamHistoryVar_ofDeterministic_sub [DecidableEq ι] [Nonempty ι]
    {P : ∀ i, S i → A i → S i → ℝ} (hP : ∀ i, IsMDPTransitionKernel (P i))
    (r : ∀ i, S i → A i → ℝ) {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν)
    {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain) :
    jointTeamHistoryVar P r ν (fun i ↦ HistoryPolicy.ofDeterministic (d' i)) -
        jointTeamHistoryVar P r ν (fun i ↦ HistoryPolicy.ofDeterministic (d i)) =
      (∑ i : ι, policyStationary (hPd' i) ⬝ᵥ teamDetAdvantage r hPd i (d' i)) -
        (Fintype.card ι : ℝ) * (teamMean r hPd' - teamMean r hPd) ^ 2 := by
  have hνm : ∀ i, IsProbDist (marginalStateDist ν i) := fun i ↦ isProbDist_marginalStateDist hν i
  have hd : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofDeterministic (d i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hνm i) (hPd i)
  have hd' : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofDeterministic (d' i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (r i) (hνm i) (hPd' i)
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hd',
    jointTeamHistoryVar_eq_teamHistoryVar hP hν hd,
    teamHistoryVar_ofDeterministic_sub r hνm hPd hPd']

end TeamVarianceDifference

/-! ### 4. Decentralized Inner Subproblem Improvement (Remark 1) -/

section DecentralizedImprovement

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- **Decentralized weak improvement:** if every player `i` weakly reduces its inner pseudo
variance at `y = teamMean r hPπ`, then the team variance weakly decreases. -/
theorem teamVar_le_of_playerPseudoVar_le {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain)
    (himp : ∀ i : ι, playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) ≤
      playerPseudoVar (r i) (hPπ i) (teamMean r hPπ)) :
    teamVar r hPπ' ≤ teamVar r hPπ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [teamVar_def, teamPseudoVar_apply]
  | inr _ =>
    have hdiff := teamVar_sub_eq_sum_playerPseudoVar_teamMean r hπ hπ' hPπ hPπ'
    have hsum : ∑ i : ι, (playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) -
        playerPseudoVar (r i) (hPπ i) (teamMean r hPπ)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (himp i)
    have hsq : 0 ≤ (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by positivity
    linarith

/-- **Decentralized strict improvement:** if every player weakly reduces its inner pseudo variance
at `y = teamMean r hPπ` and at least one player `i₀` achieves a strict reduction, then the team
variance strictly decreases. -/
theorem teamVar_lt_of_playerPseudoVar_lt {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π π' : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i)) (hπ' : ∀ i, IsStochasticMatrix (π' i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (hPπ' : ∀ i, (mdpPolicyTransitionMatrix (P i) (π' i)).IsUnichain)
    (himp : ∀ i : ι, playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) ≤
      playerPseudoVar (r i) (hPπ i) (teamMean r hPπ))
    (hstrict : ∃ i₀ : ι, playerPseudoVar (r i₀) (hPπ' i₀) (teamMean r hPπ) <
      playerPseudoVar (r i₀) (hPπ i₀) (teamMean r hPπ)) :
    teamVar r hPπ' < teamVar r hPπ := by
  obtain ⟨i₀, hi₀⟩ := hstrict
  have : Nonempty ι := ⟨i₀⟩
  have hdiff := teamVar_sub_eq_sum_playerPseudoVar_teamMean r hπ hπ' hPπ hPπ'
  have hsum : ∑ i : ι, (playerPseudoVar (r i) (hPπ' i) (teamMean r hPπ) -
      playerPseudoVar (r i) (hPπ i) (teamMean r hPπ)) < ∑ _i : ι, (0 : ℝ) :=
    Finset.sum_lt_sum (fun i _ ↦ sub_nonpos.mpr (himp i))
      ⟨i₀, Finset.mem_univ i₀, sub_neg.mpr hi₀⟩
  rw [Finset.sum_const_zero] at hsum
  have hsq : 0 ≤ (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by positivity
  linarith

/-- Deterministic specialization of `teamVar_le_of_playerPseudoVar_le`. -/
theorem teamVar_deterministic_le_of_playerPseudoVar_le {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain)
    (himp : ∀ i : ι, playerPseudoVar (r i) (hPd' i) (teamMean r hPd) ≤
      playerPseudoVar (r i) (hPd i) (teamMean r hPd)) :
    teamVar r hPd' ≤ teamVar r hPd :=
  teamVar_le_of_playerPseudoVar_le r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d' i)) hPd hPd' himp

/-- Deterministic specialization of `teamVar_lt_of_playerPseudoVar_lt`. -/
theorem teamVar_deterministic_lt_of_playerPseudoVar_lt {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (hPd' : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i))).IsUnichain)
    (himp : ∀ i : ι, playerPseudoVar (r i) (hPd' i) (teamMean r hPd) ≤
      playerPseudoVar (r i) (hPd i) (teamMean r hPd))
    (hstrict : ∃ i₀ : ι, playerPseudoVar (r i₀) (hPd' i₀) (teamMean r hPd) <
      playerPseudoVar (r i₀) (hPd i₀) (teamMean r hPd)) :
    teamVar r hPd' < teamVar r hPd :=
  teamVar_lt_of_playerPseudoVar_lt r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d' i)) hPd hPd' himp hstrict

end DecentralizedImprovement

/-! ### 5. Elementwise Sensitivity Descent Criterion -/

section TheoremThree

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

private lemma dotProduct_teamDetAdvantage_nonpos {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) {dᵢ' : S i → A i}
    (hPdᵢ' : (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ')).IsUnichain)
    (hle : ∀ s : S i, teamDetAdvantage r hPd i dᵢ' s ≤ 0) :
    policyStationary hPdᵢ' ⬝ᵥ teamDetAdvantage r hPd i dᵢ' ≤ 0 :=
  Finset.sum_nonpos fun s _ ↦
    mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hPdᵢ').nonneg s) (hle s)

/-- **Elementwise nonpositivity implies weak team-variance descent (`\label{theorem3}`, joint
deterministic profile):** if `teamDetAdvantage` is nonpositive at every `(i, s)`, then
`teamVar` does not increase. -/
theorem teamVar_le_of_elementwise_nonpos {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hle : ∀ (i : ι) (s : S i),
      teamDetAdvantage r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i (d' i) s ≤ 0) :
    teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d' i)) ≤
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) := by
  let hPd := fun j ↦ (hU j).isUnichain_deterministic (d j)
  let hPd' := fun j ↦ (hU j).isUnichain_deterministic (d' j)
  refine teamVar_deterministic_le_of_playerPseudoVar_le r hPd hPd' fun i ↦ ?_
  have hdot := dotProduct_teamDetAdvantage_nonpos r hPd i (hPd' i) (hle i)
  linarith [playerPseudoVar_teamMean_deterministic_sub_eq_dotProduct r hPd i (hPd' i)]

/-- **Elementwise strict negativity at one entry implies strict team-variance descent
(`\label{theorem3}`, joint deterministic profile):** in finite ergodic MDPs, if `teamDetAdvantage`
is nonpositive everywhere and strictly negative at some `(i₀, s₀)`, then `teamVar` strictly
decreases. -/
theorem teamVar_lt_of_elementwise_neg [∀ i, Nonempty (S i)] {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hle : ∀ (i : ι) (s : S i),
      teamDetAdvantage r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))
        i (d' i) s ≤ 0)
    (hneg : ∃ (i₀ : ι) (s₀ : S i₀),
      teamDetAdvantage r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))
        i₀ (d' i₀) s₀ < 0) :
    teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d' i)) <
      teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i)) := by
  let hU := fun j ↦ (hE j).isUnichainMDP
  let hPd := fun j ↦ (hU j).isUnichain_deterministic (d j)
  let hPd' := fun j ↦ (hU j).isUnichain_deterministic (d' j)
  obtain ⟨i₀, s₀, hs₀⟩ := hneg
  refine teamVar_deterministic_lt_of_playerPseudoVar_lt r hPd hPd' (fun i ↦ ?_) ⟨i₀, ?_⟩
  · have hdot := dotProduct_teamDetAdvantage_nonpos r hPd i (hPd' i) (hle i)
    linarith [playerPseudoVar_teamMean_deterministic_sub_eq_dotProduct r hPd i (hPd' i)]
  · have hdot_lt : policyStationary (hPd' i₀) ⬝ᵥ teamDetAdvantage r hPd i₀ (d' i₀) <
        ∑ _s : S i₀, (0 : ℝ) :=
      Finset.sum_lt_sum
        (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
          ((isProbDist_policyStationary (hPd' i₀)).nonneg s) (hle i₀ s))
        ⟨s₀, Finset.mem_univ s₀,
          mul_neg_of_pos_of_neg ((hE i₀).policyStationary_deterministic_pos (d' i₀) s₀) hs₀⟩
    rw [Finset.sum_const_zero] at hdot_lt
    linarith [playerPseudoVar_teamMean_deterministic_sub_eq_dotProduct r hPd i₀ (hPd' i₀)]

/-- **Single-player unilateral weak descent:** if player `i` finds a local
rule `dᵢ'` with `teamDetAdvantage ≤ 0` elementwise, then `Function.update d i dᵢ'` weakly reduces
`teamVar`. -/
theorem teamVar_update_le_of_elementwise_nonpos [DecidableEq ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) (i : ι) (dᵢ' : S i → A i)
    (hle : ∀ s : S i,
      teamDetAdvantage r (fun j ↦ (hU j).isUnichain_deterministic (d j)) i dᵢ' s ≤ 0) :
    teamVar r (fun j ↦ (hU j).isUnichain_deterministic (Function.update d i dᵢ' j)) ≤
      teamVar r (fun j ↦ (hU j).isUnichain_deterministic (d j)) := by
  refine teamVar_le_of_elementwise_nonpos hU r fun j s ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa only [Function.update_self] using hle s
  · simp [Function.update_of_ne hj]

/-- **Single-player unilateral strict descent:** in finite ergodic MDPs, if
player `i`'s local rule `dᵢ'` satisfies `teamDetAdvantage ≤ 0` everywhere and `< 0` at some state
`s₀ : S i`, then `Function.update d i dᵢ'` strictly reduces `teamVar`. -/
theorem teamVar_update_lt_of_elementwise_neg [DecidableEq ι] [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) (i : ι) (dᵢ' : S i → A i)
    (hle : ∀ s : S i,
      teamDetAdvantage r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))
        i dᵢ' s ≤ 0)
    (hneg : ∃ s₀ : S i,
      teamDetAdvantage r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))
        i dᵢ' s₀ < 0) :
    teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic
        (Function.update d i dᵢ' j)) <
      teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) := by
  obtain ⟨s₀, hs₀⟩ := hneg
  refine teamVar_lt_of_elementwise_neg hE r (fun j s ↦ ?_) ⟨i, s₀, ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using hle s
    · simp [Function.update_of_ne hj]
  · simpa only [Function.update_self] using hs₀

end TheoremThree

/-! ### 6. Elementwise Necessary Optimality Conditions -/

section TheoremFour

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (S i)]

/-- Nonnegativity of `teamDetAdvantage` at every stationary pure Nash equilibrium. -/
theorem teamDetAdvantage_nonneg_of_isPureStationaryTeamNashEq {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hNash : IsPureStationaryTeamNashEq (fun j ↦ (hE j).isUnichainMDP) r d)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    0 ≤ teamDetAdvantage r
      (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i dᵢ' s := by
  classical
  let hPd := fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)
  by_contra hlt
  push Not at hlt
  let dᵢ'' : S i → A i := Function.update (d i) s (dᵢ' s)
  have hle : ∀ s' : S i, teamDetAdvantage r hPd i dᵢ'' s' ≤ 0 := fun s' ↦ by
    by_cases hs' : s' = s
    · subst hs'
      have hd'' : dᵢ'' s' = dᵢ' s' := Function.update_self s' (dᵢ' s') (d i)
      have hmv := mulVec_deterministicPolicyMatrix_eq_of_apply_eq (P i)
        (teamPlayerPotential r hPd i) hd''
      simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply, hmv, hd''] at hlt ⊢
      linarith
    · have hd'' : dᵢ'' s' = d i s' := Function.update_of_ne hs' (dᵢ' s) (d i)
      have hmv := mulVec_deterministicPolicyMatrix_eq_of_apply_eq (P i)
        (teamPlayerPotential r hPd i) hd''
      simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply, hmv, hd'']
      linarith
  have hneg : teamDetAdvantage r hPd i dᵢ'' s < 0 := by
    have hd'' : dᵢ'' s = dᵢ' s := Function.update_self s (dᵢ' s) (d i)
    have hmv := mulVec_deterministicPolicyMatrix_eq_of_apply_eq (P i)
      (teamPlayerPotential r hPd i) hd''
    simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply, hmv, hd''] at hlt ⊢
    linarith
  have hvar_lt := teamVar_update_lt_of_elementwise_neg hE r d i dᵢ'' hle ⟨s, hneg⟩
  have hvar_le :=
    (isPureStationaryTeamNashEq_iff_update (fun j ↦ (hE j).isUnichainMDP) r d).mp hNash i dᵢ''
  linarith

/-- **Necessary condition for stationary pure Nash equilibria:** in finite
ergodic MDPs, every stationary pure Nash equilibrium `d` satisfies the elementwise Bellman-type
variational inequality against any local rule `dᵢ' : S i → A i`. -/
theorem necessary_condition_of_isPureStationaryTeamNashEq {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hNash : IsPureStationaryTeamNashEq (fun j ↦ (hE j).isUnichainMDP) r d)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (d i s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 ≤
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (dᵢ' s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 := by
  have h := teamDetAdvantage_nonneg_of_isPureStationaryTeamNashEq hE r hNash i dᵢ' s
  simp only [teamDetAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply] at h
  linarith

/-- **Necessary optimality condition over $\mathcal{U}^{\mathrm{SD}}$:**
every deterministic stationary policy profile `d` minimizing `teamVar` satisfies the elementwise
optimality inequality for every player `i`, local rule `dᵢ'`, and state `s`. -/
theorem necessary_optimality_condition_deterministic {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hopt : ∀ d' : ∀ j, S j → A j,
      teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) ≤
        teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d' j)))
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (d i s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 ≤
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (dᵢ' s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 :=
  necessary_condition_of_isPureStationaryTeamNashEq hE r (fun _ d' _ ↦ hopt d') i dᵢ' s

private lemma deterministic_opt_of_history_opt {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {d : ∀ i, S i → A i}
    (hopt : ∀ u : ∀ j, HistoryPolicy (S j) (A j),
      (∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j) (u j)) →
        teamHistoryVar P r ν₀ (fun j ↦ HistoryPolicy.ofDeterministic (d j)) ≤
          teamHistoryVar P r ν₀ u)
    (d' : ∀ j, S j → A j) :
    teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) ≤
      teamVar r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d' j)) := by
  let hPd := fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)
  let hPd' := fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d' j)
  have hu' : ∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j)
      (HistoryPolicy.ofDeterministic (d' j)) :=
    fun j ↦ isConvergentHistoryPolicy_ofDeterministic (r j) (hν₀ j) (hPd' j)
  simpa only [teamHistoryVar_ofDeterministic r hν₀ hPd,
    teamHistoryVar_ofDeterministic r hν₀ hPd'] using hopt _ hu'

/-- **Necessary optimality condition over $\mathcal{U}^{\mathrm{HR}}$:** every stationary
deterministic policy profile `d` attaining the minimal
`teamHistoryVar` over convergent history-dependent policies satisfies the elementwise optimality
inequality. -/
theorem necessary_optimality_condition_history {P : ∀ i, S i → A i → S i → ℝ}
    (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {d : ∀ i, S i → A i}
    (hopt : ∀ u : ∀ j, HistoryPolicy (S j) (A j),
      (∀ j, IsConvergentHistoryPolicy (P j) (r j) (ν₀ j) (u j)) →
        teamHistoryVar P r ν₀ (fun j ↦ HistoryPolicy.ofDeterministic (d j)) ≤
          teamHistoryVar P r ν₀ u)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (d i s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 ≤
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (dᵢ' s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 :=
  necessary_optimality_condition_deterministic hE r
    (deterministic_opt_of_history_opt hE r hν₀ hopt) i dᵢ' s

private lemma history_opt_of_jointHistory_opt [DecidableEq ι]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {d : ∀ i, S i → A i}
    (hopt : ∀ u : ∀ j, HistoryPolicy (S j) (A j),
      (∀ j, IsConvergentHistoryPolicy (P j) (r j) (marginalStateDist ν j) (u j)) →
        jointTeamHistoryVar P r ν (fun j ↦ HistoryPolicy.ofDeterministic (d j)) ≤
          jointTeamHistoryVar P r ν u)
    (u : ∀ j, HistoryPolicy (S j) (A j))
    (hu : ∀ j, IsConvergentHistoryPolicy (P j) (r j) (marginalStateDist ν j) (u j)) :
    teamHistoryVar P r (marginalStateDist ν) (fun j ↦ HistoryPolicy.ofDeterministic (d j)) ≤
      teamHistoryVar P r (marginalStateDist ν) u := by
  have hP : ∀ j, IsMDPTransitionKernel (P j) := fun j ↦ (hE j).isMDPTransitionKernel
  have hd : ∀ j, IsConvergentHistoryPolicy (P j) (r j) (marginalStateDist ν j)
      (HistoryPolicy.ofDeterministic (d j)) :=
    fun j ↦ isConvergentHistoryPolicy_ofDeterministic (r j) (isProbDist_marginalStateDist hν j)
      (((hE j).isUnichainMDP).isUnichain_deterministic (d j))
  simpa only [jointTeamHistoryVar_eq_teamHistoryVar hP hν hd,
    jointTeamHistoryVar_eq_teamHistoryVar hP hν hu] using hopt u hu

/-- **Necessary optimality condition on the coupled joint stochastic game:** every stationary
deterministic policy profile `d` minimizing
`jointTeamHistoryVar P r ν` over convergent local-history policies satisfies the elementwise
optimality inequality. -/
theorem necessary_optimality_condition_jointHistory [DecidableEq ι]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {d : ∀ i, S i → A i}
    (hopt : ∀ u : ∀ j, HistoryPolicy (S j) (A j),
      (∀ j, IsConvergentHistoryPolicy (P j) (r j) (marginalStateDist ν j) (u j)) →
        jointTeamHistoryVar P r ν (fun j ↦ HistoryPolicy.ofDeterministic (d j)) ≤
          jointTeamHistoryVar P r ν u)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (d i s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 ≤
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
        teamPlayerPotential r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j)) i) s +
      (r i s (dᵢ' s) -
        teamMean r (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic (d j))) ^ 2 :=
  necessary_optimality_condition_history hE r (fun j ↦ isProbDist_marginalStateDist hν j)
    (history_opt_of_jointHistory_opt hE r hν hopt) i dᵢ' s

/-- Unconditional instantiation of `\label{theorem4}` on `optimalTeamPolicy`. -/
theorem necessary_optimality_condition_optimalTeamPolicy [∀ i, Nonempty (A i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (i : ι) (dᵢ' : S i → A i) (s : S i) :
    (mdpPolicyTransitionMatrix (P i)
        (deterministicPolicyMatrix (optimalTeamPolicy (fun j ↦ (hE j).isUnichainMDP) r i)) *ᵥ
        teamPlayerPotential r
          (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic
            (optimalTeamPolicy (fun k ↦ (hE k).isUnichainMDP) r j)) i) s +
      (r i s (optimalTeamPolicy (fun j ↦ (hE j).isUnichainMDP) r i s) -
        teamMean r
          (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic
            (optimalTeamPolicy (fun k ↦ (hE k).isUnichainMDP) r j))) ^ 2 ≤
    (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix dᵢ') *ᵥ
        teamPlayerPotential r
          (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic
            (optimalTeamPolicy (fun k ↦ (hE k).isUnichainMDP) r j)) i) s +
      (r i s (dᵢ' s) -
        teamMean r
          (fun j ↦ ((hE j).isUnichainMDP).isUnichain_deterministic
            (optimalTeamPolicy (fun k ↦ (hE k).isUnichainMDP) r j))) ^ 2 :=
  necessary_condition_of_isPureStationaryTeamNashEq hE r
    (isPureStationaryTeamNashEq_optimalTeamPolicy (fun j ↦ (hE j).isUnichainMDP) r) i dᵢ' s

end TheoremFour

end Papers.arxiv_2507_22335

