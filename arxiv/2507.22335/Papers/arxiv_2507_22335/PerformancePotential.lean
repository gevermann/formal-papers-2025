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

public import Papers.arxiv_2507_22335.TeamVariance

/-!
# Pseudo-Variance Performance Potentials and Single-Player Performance Difference Formulas

Pseudo-variance performance potentials (relative value / bias vectors), series representations, and
single-player Cao–Howard performance difference formulas for Li Xia's preprint *Team Variance
Optimization of $n$-Player Stochastic Games with Separately Controlled Chains*
(`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Pseudo-variance performance potential**: policy Poisson equations, zero
   stationary mean normalization, uniqueness up to additive constants, exact ordinary infinite
   series convergence under closed-class or global aperiodicity, and Cesàro infinite-series
   convergence for arbitrary unichain policies for `playerPseudoPotential` and
   `teamPlayerPotential`.
2. **Single-player pseudo-variance difference formula**: exact performance
   difference identities for `playerPseudoVar` across randomized stationary, deterministic
   stationary, and embedded history-dependent policies.

## Main declarations

* `mulVec_deterministicPolicyMatrix_apply`, `mulVec_deterministicPolicyMatrix_eq_of_apply_eq`.
* `isPolicyPoisson_playerPseudoPotential`, `playerPseudoVar_add_playerPseudoPotential`,
  `playerPseudoVar_add_playerPseudoPotential_deterministic`,
  `policyStationary_dotProduct_playerPseudoPotential`,
  `eq_playerPseudoPotential_add_dotProduct_of_isPolicyPoisson`,
  `tendsto_sum_playerPseudoPotential_of_isAperiodic_on_closedClass`,
  `tendsto_sum_playerPseudoPotential_of_isAperiodic`,
  `tendsto_sum_playerPseudoPotential_deterministic_of_isAperiodic`,
  `tendsto_cesaro_sum_playerPseudoPotential`,
  `isPolicyPoisson_teamPlayerPotential`, `policyStationary_dotProduct_teamPlayerPotential`.
* `playerPseudoVar_sub_playerPseudoVar`, `playerPseudoVar_deterministic_sub`,
  `playerHistoryPseudoVar_ofDeterministic_sub`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}` (lines 664–703):
* `\label{eq_bias}`: `playerPseudoPotential`, `teamPlayerPotential`,
  `isPolicyPoisson_playerPseudoPotential`, `playerPseudoVar_add_playerPseudoPotential`,
  `playerPseudoVar_add_playerPseudoPotential_deterministic`,
  `policyStationary_dotProduct_playerPseudoPotential`,
  `tendsto_sum_playerPseudoPotential_of_isAperiodic`,
  `tendsto_sum_playerPseudoPotential_deterministic_of_isAperiodic`,
  `tendsto_cesaro_sum_playerPseudoPotential`.
* `\label{eq_diffi}`: `playerPseudoVar_sub_playerPseudoVar`, `playerPseudoVar_deterministic_sub`,
  `playerHistoryPseudoVar_ofDeterministic_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

private lemma sub_stationaryMatrix_mulVec_apply {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (t : ℕ) (s : S) :
    ((((mdpPolicyTransitionMatrix P π) ^ t - hPπ.stationaryMatrix) *ᵥ mdpPolicyCost c π) s) =
      (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s -
        policyAverageCost c hPπ := by
  rw [Matrix.sub_mulVec, Pi.sub_apply]
  congr 1

private lemma sum_sub_stationaryMatrix_mulVec_apply {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (N : ℕ) (s : S) :
    ((∑ t ∈ Finset.range N, ((mdpPolicyTransitionMatrix P π) ^ t - hPπ.stationaryMatrix)) *ᵥ
        mdpPolicyCost c π) s =
      ∑ t ∈ Finset.range N,
        ((((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s -
          policyAverageCost c hPπ) := by
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ sub_stationaryMatrix_mulVec_apply c hPπ t s

/-- Pointwise evaluation of `(mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d) *ᵥ v) s`.
-/
@[simp, grind =]
lemma mulVec_deterministicPolicyMatrix_apply {S₀ A₀ : Type*} [Fintype S₀] [Fintype A₀]
    (P₀ : S₀ → A₀ → S₀ → ℝ) (d : S₀ → A₀) (v : S₀ → ℝ) (s : S₀) :
    (mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d) *ᵥ v) s =
      ∑ s' : S₀, P₀ s (d s) s' * v s' := by
  simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]

/-- Pointwise congruence of `(P^{d} v)(s)` when two deterministic rules agree at state `s`. -/
lemma mulVec_deterministicPolicyMatrix_eq_of_apply_eq {S₀ A₀ : Type*}
    [Fintype S₀] [Fintype A₀] (P₀ : S₀ → A₀ → S₀ → ℝ) {d₁ d₂ : S₀ → A₀} (v : S₀ → ℝ)
    {s : S₀} (hs : d₁ s = d₂ s) :
    (mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d₁) *ᵥ v) s =
      (mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d₂) *ᵥ v) s := by
  rw [mulVec_deterministicPolicyMatrix_apply, mulVec_deterministicPolicyMatrix_apply, hs]

/-! ### 1. Pseudo-Variance Performance Potential and Series Representations -/

section PerformancePotential

section SinglePlayerPotential

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- `(playerPseudoVar r hPπ y, playerPseudoPotential r hPπ y)` solves the policy Poisson equation
for the stage cost `(r s a - y)^2`. -/
theorem isPolicyPoisson_playerPseudoPotential {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    IsPolicyPoisson P (fun s a ↦ (r s a - y) ^ 2) π
      (playerPseudoVar r hPπ y) (playerPseudoPotential r hPπ y) := by
  rw [playerPseudoVar_apply, playerPseudoPotential_def]
  exact isPolicyPoisson_policyAverageCost_policyBias (fun s a ↦ (r s a - y) ^ 2) hPπ

/-- Pointwise Poisson equation satisfied by `playerPseudoPotential`. -/
theorem playerPseudoVar_add_playerPseudoPotential {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (s : S) :
    playerPseudoVar r hPπ y + playerPseudoPotential r hPπ y s =
      mdpPolicyCost (fun s' a ↦ (r s' a - y) ^ 2) π s +
        (mdpPolicyTransitionMatrix P π *ᵥ playerPseudoPotential r hPπ y) s :=
  isPolicyPoisson_playerPseudoPotential r hPπ y s

/-- Deterministic-policy evaluation of the Poisson equation for `playerPseudoPotential`. -/
theorem playerPseudoVar_add_playerPseudoPotential_deterministic {P : S → A → S → ℝ}
    (r : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (y : ℝ) (s : S) :
    playerPseudoVar r hPd y + playerPseudoPotential r hPd y s =
      (r s (d s) - y) ^ 2 + ∑ s' : S, P s (d s) s' * playerPseudoPotential r hPd y s' := by
  rw [playerPseudoVar_add_playerPseudoPotential r hPd y s,
    mdpPolicyCost_deterministicPolicyMatrix, mulVec_deterministicPolicyMatrix_apply]

/-- Zero stationary mean normalization `π_stat ⬝ᵥ playerPseudoPotential r hPπ y = 0`. -/
theorem policyStationary_dotProduct_playerPseudoPotential {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    policyStationary hPπ ⬝ᵥ playerPseudoPotential r hPπ y = 0 := by
  rw [playerPseudoPotential_def]
  exact policyStationary_dotProduct_policyBias (fun s a ↦ (r s a - y) ^ 2) hPπ

/-- Every solution `(g, h)` of the pseudo-variance policy Poisson equation differs from
`playerPseudoPotential r hPπ y` by the constant `(policyStationary hPπ ⬝ᵥ h) • 1`. -/
theorem eq_playerPseudoPotential_add_dotProduct_of_isPolicyPoisson {P : S → A → S → ℝ}
    {r : S → A → ℝ} {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    {y g : ℝ} {h : S → ℝ} (hPoiss : IsPolicyPoisson P (fun s a ↦ (r s a - y) ^ 2) π g h) :
    h = playerPseudoPotential r hPπ y + (policyStationary hPπ ⬝ᵥ h) • (1 : S → ℝ) := by
  rw [playerPseudoPotential_def]
  exact eq_policyBias_add_dotProduct_of_isPolicyPoisson hPπ hPoiss

/-- **Infinite-series convergence under closed-class aperiodicity:** when the
unique closed communicating class of `P^π` is aperiodic, the accumulated expected pseudo-variance
bias converges to `playerPseudoPotential r hPπ y s`. -/
theorem tendsto_sum_playerPseudoPotential_of_isAperiodic_on_closedClass
    {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : ∀ x ∈ hPπ.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < ((mdpPolicyTransitionMatrix P π) ^ k) x x)
    (y : ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
      ((((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ
        mdpPolicyCost (fun s' a ↦ (r s' a - y) ^ 2) π) s - playerPseudoVar r hPπ y))
      atTop (𝓝 (playerPseudoPotential r hPπ y s)) := by
  let c : S → A → ℝ := fun s' a ↦ (r s' a - y) ^ 2
  have hmat := hPπ.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass hAp
  have hlim : Tendsto (fun N : ℕ ↦
      ((∑ t ∈ Finset.range N, ((mdpPolicyTransitionMatrix P π) ^ t - hPπ.stationaryMatrix)) *ᵥ
        mdpPolicyCost c π) s) atTop (𝓝 ((hPπ.deviationMatrix *ᵥ mdpPolicyCost c π) s)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat s) s').mul
        (tendsto_const_nhds (x := mdpPolicyCost c π s')))
  rw [playerPseudoPotential_apply, policyBias_apply]
  refine hlim.congr fun N ↦ ?_
  rw [sum_sub_stationaryMatrix_mulVec_apply c hPπ N s, ← playerPseudoVar_apply]

/-- **Infinite-series representation under aperiodicity:** for an aperiodic
unichain policy `P^π`, the accumulated expected bias series converges directly to
`playerPseudoPotential r hPπ y s`. -/
theorem tendsto_sum_playerPseudoPotential_of_isAperiodic {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) (y : ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
      ((((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ
        mdpPolicyCost (fun s' a ↦ (r s' a - y) ^ 2) π) s - playerPseudoVar r hPπ y))
      atTop (𝓝 (playerPseudoPotential r hPπ y s)) :=
  tendsto_sum_playerPseudoPotential_of_isAperiodic_on_closedClass r hPπ
    (fun x _ ↦ (Matrix.isAperiodic_iff _).mp hAp x) y s

/-- **Deterministic infinite-series representation under aperiodicity:**
$\sum_{t=0}^{\infty} (\mathbb{E}[(r(s_t, d(s_t)) - y)^2 \mid s_0 = s] - J^d_\sigma(y)) = g^d(s)$.
-/
theorem tendsto_sum_playerPseudoPotential_deterministic_of_isAperiodic {P : S → A → S → ℝ}
    (r : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic)
    (y : ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
      ((((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) *ᵥ
        fun s' ↦ (r s' (d s') - y) ^ 2) s - playerPseudoVar r hPd y))
      atTop (𝓝 (playerPseudoPotential r hPd y s)) := by
  have hcost : (fun s' ↦ (r s' (d s') - y) ^ 2) =
      mdpPolicyCost (fun s' a ↦ (r s' a - y) ^ 2) (deterministicPolicyMatrix d) :=
    funext fun s' ↦
      (mdpPolicyCost_deterministicPolicyMatrix (fun s'' a ↦ (r s'' a - y) ^ 2) d s').symm
  simpa only [hcost] using tendsto_sum_playerPseudoPotential_of_isAperiodic r hPd hAp y s

/-- **Cesàro infinite-series convergence for all unichain policies:** without
assuming aperiodicity, the Cesàro-averaged partial bias sums converge to
`playerPseudoPotential r hPπ y s`. -/
theorem tendsto_cesaro_sum_playerPseudoPotential {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
      ((((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ
        mdpPolicyCost (fun s' a ↦ (r s' a - y) ^ 2) π) s - playerPseudoVar r hPπ y))
      atTop (𝓝 (playerPseudoPotential r hPπ y s)) := by
  let c : S → A → ℝ := fun s' a ↦ (r s' a - y) ^ 2
  have hmat := hPπ.tendsto_cesaro_sum_pow_sub_stationaryMatrix
  have hlim : Tendsto (fun N : ℕ ↦
      (((1 / (N : ℝ)) • ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
        ((mdpPolicyTransitionMatrix P π) ^ t - hPπ.stationaryMatrix)) *ᵥ
        mdpPolicyCost c π) s) atTop (𝓝 ((hPπ.deviationMatrix *ᵥ mdpPolicyCost c π) s)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat s) s').mul
        (tendsto_const_nhds (x := mdpPolicyCost c π s')))
  rw [playerPseudoPotential_apply, policyBias_apply]
  refine hlim.congr fun N ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [sum_sub_stationaryMatrix_mulVec_apply c hPπ n s, ← playerPseudoVar_apply]

end SinglePlayerPotential

section MultiPlayerPotential

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Player `i`'s team-variance potential `teamPlayerPotential r hPπ i` solves the policy Poisson
equation at `y = teamMean r hPπ`. -/
theorem isPolicyPoisson_teamPlayerPotential {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) :
    IsPolicyPoisson (P i) (fun s a ↦ (r i s a - teamMean r hPπ) ^ 2) (π i)
      (playerPseudoVar (r i) (hPπ i) (teamMean r hPπ)) (teamPlayerPotential r hPπ i) :=
  isPolicyPoisson_playerPseudoPotential (r i) (hPπ i) (teamMean r hPπ)

/-- Zero stationary mean normalization `policyStationary (hPπ i) ⬝ᵥ teamPlayerPotential = 0`. -/
theorem policyStationary_dotProduct_teamPlayerPotential {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) :
    policyStationary (hPπ i) ⬝ᵥ teamPlayerPotential r hPπ i = 0 :=
  policyStationary_dotProduct_playerPseudoPotential (r i) (hPπ i) (teamMean r hPπ)

end MultiPlayerPotential

end PerformancePotential

/-! ### 2. Single-Player Pseudo-Variance Performance Difference Formula -/

section SinglePlayerDifference

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Single-player pseudo-variance performance difference formula (`\label{eq_diffi}`, general
randomized stationary policies):** exact difference `playerPseudoVar r hP₂ y -
playerPseudoVar r hP₁ y` in terms of `policyStationary hP₂` and `playerPseudoPotential r hP₁ y`. -/
theorem playerPseudoVar_sub_playerPseudoVar {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π₁ π₂ : Matrix S A ℝ} (hP₁ : (mdpPolicyTransitionMatrix P π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P π₂).IsUnichain) (y : ℝ) :
    playerPseudoVar r hP₂ y - playerPseudoVar r hP₁ y =
      policyStationary hP₂ ⬝ᵥ
        ((mdpPolicyTransitionMatrix P π₂ - mdpPolicyTransitionMatrix P π₁) *ᵥ
            playerPseudoPotential r hP₁ y +
          mdpPolicyCost (fun s a ↦ (r s a - y) ^ 2) π₂ -
          mdpPolicyCost (fun s a ↦ (r s a - y) ^ 2) π₁) := by
  let c : S → A → ℝ := fun s a ↦ (r s a - y) ^ 2
  rw [playerPseudoVar_apply, playerPseudoVar_apply,
    policyAverageCost_sub_policyAverageCost c hP₁ hP₂]
  congr 1; ext s
  have hPoiss := isPolicyPoisson_policyAverageCost_policyBias c hP₁ s
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Matrix.sub_mulVec, playerPseudoPotential_def, c] at hPoiss ⊢
  linarith

/-- **Single-player pseudo-variance performance difference formula (`\label{eq_diffi}`,
deterministic stationary policies):**
$J^{d'}_{\sigma}(y) - J^d_{\sigma}(y) = \bm{\pi}^{d'}[(P^{d'} - P^d)\bm{g}^d(y) +
(r^{d'} - y\bm{1})^2_\odot - (r^d - y\bm{1})^2_\odot]$. -/
theorem playerPseudoVar_deterministic_sub {P : S → A → S → ℝ} (r : S → A → ℝ) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain) (y : ℝ) :
    playerPseudoVar r hPd' y - playerPseudoVar r hPd y =
      policyStationary hPd' ⬝ᵥ
        ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d') -
            mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) *ᵥ
            playerPseudoPotential r hPd y +
          (fun s ↦ (r s (d' s) - y) ^ 2) -
          (fun s ↦ (r s (d s) - y) ^ 2)) := by
  rw [playerPseudoVar_sub_playerPseudoVar r hPd hPd' y]
  congr 1; ext s
  simp only [Pi.add_apply, Pi.sub_apply, mdpPolicyCost_deterministicPolicyMatrix]

/-- Embedded history-dependent bridge for the single-player performance difference formula. -/
theorem playerHistoryPseudoVar_ofDeterministic_sub {P : S → A → S → ℝ} (r : S → A → ℝ)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {d d' : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hPd' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d')).IsUnichain) (y : ℝ) :
    playerHistoryPseudoVar P r ν₀ (HistoryPolicy.ofDeterministic d') y -
        playerHistoryPseudoVar P r ν₀ (HistoryPolicy.ofDeterministic d) y =
      policyStationary hPd' ⬝ᵥ
        ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d') -
            mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) *ᵥ
            playerPseudoPotential r hPd y +
          (fun s ↦ (r s (d' s) - y) ^ 2) -
          (fun s ↦ (r s (d s) - y) ^ 2)) := by
  rw [playerHistoryPseudoVar_ofDeterministic r hν₀ hPd' y,
    playerHistoryPseudoVar_ofDeterministic r hν₀ hPd y,
    playerPseudoVar_deterministic_sub r hPd hPd' y]

end SinglePlayerDifference

end Papers.arxiv_2507_22335
