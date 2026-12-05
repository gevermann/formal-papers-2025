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

public import Papers.arxiv_2507_22335.ErgodicHistory
public import Papers.arxiv_2507_22335.PseudoTeamVariance

/-!
# Team Variance, Pseudo Team Variance, and Stationary Policy Bridges

Multi-player history-dependent and stationary team variance definitions, ANOVA decompositions, and
history-to-stationary bridges for Li Xia's preprint *Team Variance Optimization of $n$-Player
Stochastic Games with Separately Controlled Chains* (`arXiv:2507.22335v1`), proved under standard
Lean axioms:

1. **Multi-player team variance for history-dependent policies**: building on `HistoryPolicy` and
   `historyCesaroAvg` from `Papers.arxiv_2507_22335.ErgodicHistory`, we define convergent
   history-dependent policies (`IsConvergentHistoryPolicy`) together with single-player and team
   long-run means, pseudo variances, and variances (`playerHistoryMean`, `playerHistoryPseudoVar`,
   `playerHistoryVar`, `teamHistoryMean`, `teamHistoryPseudoVar`, `teamHistoryVar`), proving Cesàro
   convergence of squared deviations, quadratic shift identities, and the multi-player ANOVA
   decomposition.
2. **Stationary and deterministic policy team variance and exact bridges**: we define stationary
   unichain long-run means, pseudo variances, and variances (`playerMean`, `playerPseudoVar`,
   `playerVar`, `teamMean`, `teamPseudoVar`, `teamVar`), prove their ANOVA and quadratic shift
   identities, and establish exact bridges identifying embedded stationary randomized and
   deterministic policies with the history-dependent objectives.

## Main declarations

* `IsConvergentHistoryPolicy`, `playerHistoryMean`, `playerHistoryPseudoVar`, `playerHistoryVar`,
  `tendsto_historyCesaroAvg_playerHistoryMean`, `tendsto_historyCesaroAvg_pseudoVar`,
  `playerHistoryPseudoVar_eq_playerHistoryVar_add`, `teamHistoryMean`, `teamHistoryPseudoVar`,
  `teamHistoryVar`, `tendsto_sum_historyCesaroAvg_teamHistoryPseudoVar`,
  `tendsto_sum_historyCesaroAvg_teamHistoryVar`, `teamHistoryVar_eq_sum_var_add_between`,
  `teamHistoryPseudoVar_eq_teamHistoryVar_add`, `teamHistoryVar_eq_teamHistoryPseudoVar_sub`,
  `teamHistoryVar_eq_sum_pseudoVar_sub`, `teamHistoryVar_le_teamHistoryPseudoVar`,
  `isLeast_range_teamHistoryPseudoVar`.
* `playerMean`, `playerPseudoVar`, `playerVar`, `isConvergentHistoryPolicy_ofStationary`,
  `playerHistoryMean_ofStationary`, `playerHistoryPseudoVar_ofStationary`,
  `playerHistoryVar_ofStationary`, `isConvergentHistoryPolicy_ofDeterministic`,
  `playerHistoryMean_ofDeterministic`, `playerHistoryPseudoVar_ofDeterministic`,
  `playerHistoryVar_ofDeterministic`, `playerPseudoVar_eq_playerVar_add`, `teamMean`,
  `teamPseudoVar`, `teamVar`, `teamHistoryMean_ofStationary`, `teamHistoryPseudoVar_ofStationary`,
  `teamHistoryVar_ofStationary`, `teamHistoryMean_ofDeterministic`,
  `teamHistoryPseudoVar_ofDeterministic`, `teamHistoryVar_ofDeterministic`,
  `teamVar_eq_sum_var_add_between`, `teamPseudoVar_eq_teamVar_add`,
  `teamVar_eq_teamPseudoVar_sub`, `teamVar_eq_sum_pseudoVar_sub`, `teamVar_le_teamPseudoVar`,
  `isLeast_range_teamPseudoVar`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* Section `\label{section_model}`: `IsConvergentHistoryPolicy`,
  `playerHistoryMean`, `playerHistoryVar`, `teamHistoryMean`, `teamHistoryVar`,
  `teamHistoryVar_eq_sum_var_add_between`, `playerMean`, `playerVar`, `teamMean`, `teamVar`,
  `teamVar_eq_sum_var_add_between`.
* Section `\label{section_result}`: `playerHistoryPseudoVar`, `teamHistoryPseudoVar`,
  `tendsto_historyCesaroAvg_pseudoVar`, `teamHistoryPseudoVar_eq_teamHistoryVar_add`,
  `teamHistoryVar_eq_teamHistoryPseudoVar_sub`, `teamHistoryVar_eq_sum_pseudoVar_sub`,
  `playerPseudoVar`, `teamPseudoVar`, `teamPseudoVar_eq_teamVar_add`,
  `teamVar_eq_teamPseudoVar_sub`, `teamVar_eq_sum_pseudoVar_sub`,
  `teamHistoryVar_ofStationary`, `teamHistoryVar_ofDeterministic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

private lemma sum_sq_sub_eq_card_mul_sq_add {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℝ) (y : ℝ) :
    let μbar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, m i
    ∑ i : ι, (y - m i) ^ 2 =
      (Fintype.card ι : ℝ) * (y - μbar) ^ 2 + ∑ i : ι, (m i - μbar) ^ 2 := by
  dsimp only
  set μbar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, m i
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_m : ∑ i : ι, m i = (Fintype.card ι : ℝ) * μbar := by
    dsimp only [μbar]; rw [mul_inv_cancel_left₀ hn]
  have hzero : ∑ i : ι, (μbar - m i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_m, sub_self]
  have hexp (i : ι) :
      (y - m i) ^ 2 = (y - μbar) ^ 2 + 2 * (y - μbar) * (μbar - m i) + (m i - μbar) ^ 2 := by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### 1. Multi-Player Team Variance for History-Dependent Policies -/

section HistoryTeamVariance

section SinglePlayerHistory

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- A history-dependent policy `u` is **convergent** for `(P, r, ν₀)` if it is valid and the
Cesàro averages of both `r` and `r ^ 2` converge. -/
def IsConvergentHistoryPolicy (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) : Prop :=
  IsHistoryPolicy u ∧
    (∃ m : ℝ, Tendsto (historyCesaroAvg P ν₀ r u) atTop (𝓝 m)) ∧
    (∃ m₂ : ℝ, Tendsto (historyCesaroAvg P ν₀ (fun s a ↦ (r s a) ^ 2) u) atTop (𝓝 m₂))

lemma isConvergentHistoryPolicy_def (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    IsConvergentHistoryPolicy P r ν₀ u =
      (IsHistoryPolicy u ∧
        (∃ m : ℝ, Tendsto (historyCesaroAvg P ν₀ r u) atTop (𝓝 m)) ∧
        (∃ m₂ : ℝ, Tendsto (historyCesaroAvg P ν₀ (fun s a ↦ (r s a) ^ 2) u) atTop (𝓝 m₂))) :=
  rfl

@[simp, grind =]
lemma isConvergentHistoryPolicy_iff (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    IsConvergentHistoryPolicy P r ν₀ u ↔
      IsHistoryPolicy u ∧
        (∃ m : ℝ, Tendsto (historyCesaroAvg P ν₀ r u) atTop (𝓝 m)) ∧
        (∃ m₂ : ℝ, Tendsto (historyCesaroAvg P ν₀ (fun s a ↦ (r s a) ^ 2) u) atTop (𝓝 m₂)) :=
  Iff.rfl

/-- Long-run average reward of a single player under a history-dependent policy `u`. -/
noncomputable def playerHistoryMean (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) : ℝ :=
  limUnder atTop (historyCesaroAvg P ν₀ r u)

lemma playerHistoryMean_def (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    playerHistoryMean P r ν₀ u = limUnder atTop (historyCesaroAvg P ν₀ r u) := rfl

/-- Long-run pseudo variance of a single player evaluated at scalar pseudo mean `y`. -/
noncomputable def playerHistoryPseudoVar (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) (y : ℝ) : ℝ :=
  limUnder atTop (historyCesaroAvg P ν₀ (fun s a ↦ (r s a - y) ^ 2) u)

lemma playerHistoryPseudoVar_def (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    playerHistoryPseudoVar P r ν₀ u =
      fun y ↦ limUnder atTop (historyCesaroAvg P ν₀ (fun s a ↦ (r s a - y) ^ 2) u) := rfl

lemma playerHistoryPseudoVar_apply (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) (y : ℝ) :
    playerHistoryPseudoVar P r ν₀ u y =
      limUnder atTop (historyCesaroAvg P ν₀ (fun s a ↦ (r s a - y) ^ 2) u) := rfl

/-- Long-run reward variance of a single player under a history-dependent policy `u`. -/
noncomputable def playerHistoryVar (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) : ℝ :=
  playerHistoryPseudoVar P r ν₀ u (playerHistoryMean P r ν₀ u)

lemma playerHistoryVar_def (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    playerHistoryVar P r ν₀ u =
      playerHistoryPseudoVar P r ν₀ u (playerHistoryMean P r ν₀ u) := rfl

@[simp, grind =]
lemma playerHistoryPseudoVar_playerHistoryMean (P : S → A → S → ℝ) (r : S → A → ℝ) (ν₀ : S → ℝ)
    (u : HistoryPolicy S A) :
    playerHistoryPseudoVar P r ν₀ u (playerHistoryMean P r ν₀ u) =
      playerHistoryVar P r ν₀ u := rfl

private lemma historyStageCost_sub_sq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A}
    (hu : IsHistoryPolicy u) (y : ℝ) (t : ℕ) :
    historyStageCost P ν₀ (fun s a ↦ (r s a - y) ^ 2) u t =
      historyStageCost P ν₀ (fun s a ↦ (r s a) ^ 2) u t -
        2 * y * historyStageCost P ν₀ r u t + y ^ 2 := by
  simp_rw [historyStageCost_apply]
  have h1 : ∀ s a, stateActionDist P ν₀ u t s a * (r s a - y) ^ 2 =
      stateActionDist P ν₀ u t s a * (r s a) ^ 2 -
        2 * y * (stateActionDist P ν₀ u t s a * r s a) +
        stateActionDist P ν₀ u t s a * y ^ 2 := fun s a ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_stateActionDist hP hν₀ hu t, one_mul]

private lemma tendsto_historyCesaroAvg_sub_sq_explicit {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {r : S → A → ℝ} {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {u : HistoryPolicy S A} (hu : IsConvergentHistoryPolicy P r ν₀ u) (y : ℝ) :
    Tendsto (historyCesaroAvg P ν₀ (fun s a ↦ (r s a - y) ^ 2) u) atTop
      (𝓝 (limUnder atTop (historyCesaroAvg P ν₀ (fun s a ↦ (r s a) ^ 2) u) -
        2 * y * playerHistoryMean P r ν₀ u + y ^ 2)) := by
  have hlim := ((tendsto_nhds_limUnder hu.2.2).sub
    ((tendsto_const_nhds (x := 2 * y)).mul (tendsto_nhds_limUnder hu.2.1))).add
    (tendsto_const_nhds (x := y ^ 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  simp_rw [historyCesaroAvg_apply, historyStageCost_sub_sq hP r hν₀ hu.1 y,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hTne]

/-- Convergence of the Cesàro average reward to `playerHistoryMean`. -/
theorem tendsto_historyCesaroAvg_playerHistoryMean {P : S → A → S → ℝ} {r : S → A → ℝ}
    {ν₀ : S → ℝ} {u : HistoryPolicy S A} (hu : IsConvergentHistoryPolicy P r ν₀ u) :
    Tendsto (historyCesaroAvg P ν₀ r u) atTop (𝓝 (playerHistoryMean P r ν₀ u)) :=
  tendsto_nhds_limUnder hu.2.1

/-- Convergence of the Cesàro average squared deviation `(r - y)^2` to `playerHistoryPseudoVar`
for every `y : ℝ` and every convergent history-dependent policy. -/
theorem tendsto_historyCesaroAvg_pseudoVar {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {r : S → A → ℝ} {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A}
    (hu : IsConvergentHistoryPolicy P r ν₀ u) (y : ℝ) :
    Tendsto (historyCesaroAvg P ν₀ (fun s a ↦ (r s a - y) ^ 2) u) atTop
      (𝓝 (playerHistoryPseudoVar P r ν₀ u y)) := by
  have heq := tendsto_historyCesaroAvg_sub_sq_explicit hP hν₀ hu y
  rw [playerHistoryPseudoVar_apply, heq.limUnder_eq]
  exact heq

/-- Exact quadratic expansion of `playerHistoryPseudoVar` around `playerHistoryMean`. -/
theorem playerHistoryPseudoVar_eq_playerHistoryVar_add {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {r : S → A → ℝ} {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {u : HistoryPolicy S A} (hu : IsConvergentHistoryPolicy P r ν₀ u) (y : ℝ) :
    playerHistoryPseudoVar P r ν₀ u y =
      playerHistoryVar P r ν₀ u + (y - playerHistoryMean P r ν₀ u) ^ 2 := by
  have hval (z : ℝ) : playerHistoryPseudoVar P r ν₀ u z =
      limUnder atTop (historyCesaroAvg P ν₀ (fun s a ↦ (r s a) ^ 2) u) -
        2 * z * playerHistoryMean P r ν₀ u + z ^ 2 :=
    (tendsto_historyCesaroAvg_sub_sq_explicit hP hν₀ hu z).limUnder_eq
  rw [hval y, playerHistoryVar_def, hval (playerHistoryMean P r ν₀ u)]; ring

end SinglePlayerHistory

section MultiPlayerHistory

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Team long-run mean reward `|ι|⁻¹ * ∑ i, playerHistoryMean (P i) (r i) (ν₀ i) (u i)`. -/
noncomputable def teamHistoryMean (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, playerHistoryMean (P i) (r i) (ν₀ i) (u i)

lemma teamHistoryMean_def (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    teamHistoryMean P r ν₀ u =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, playerHistoryMean (P i) (r i) (ν₀ i) (u i) := rfl

/-- Team long-run pseudo variance `∑ i, playerHistoryPseudoVar (P i) (r i) (ν₀ i) (u i) y`. -/
noncomputable def teamHistoryPseudoVar (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) (y : ℝ) : ℝ :=
  ∑ i : ι, playerHistoryPseudoVar (P i) (r i) (ν₀ i) (u i) y

lemma teamHistoryPseudoVar_def (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    teamHistoryPseudoVar P r ν₀ u =
      fun y ↦ ∑ i : ι, playerHistoryPseudoVar (P i) (r i) (ν₀ i) (u i) y := rfl

lemma teamHistoryPseudoVar_apply (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) (y : ℝ) :
    teamHistoryPseudoVar P r ν₀ u y =
      ∑ i : ι, playerHistoryPseudoVar (P i) (r i) (ν₀ i) (u i) y := rfl

/-- Team long-run variance evaluated at the team long-run mean `teamHistoryMean P r ν₀ u`. -/
noncomputable def teamHistoryVar (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) : ℝ :=
  teamHistoryPseudoVar P r ν₀ u (teamHistoryMean P r ν₀ u)

lemma teamHistoryVar_def (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
    (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    teamHistoryVar P r ν₀ u = teamHistoryPseudoVar P r ν₀ u (teamHistoryMean P r ν₀ u) := rfl

@[simp, grind =]
lemma teamHistoryPseudoVar_teamHistoryMean (P : ∀ i, S i → A i → S i → ℝ)
    (r : ∀ i, S i → A i → ℝ) (ν₀ : ∀ i, S i → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i)) :
    teamHistoryPseudoVar P r ν₀ u (teamHistoryMean P r ν₀ u) = teamHistoryVar P r ν₀ u := rfl

/-- The sum of player Cesàro averages of `(r_i - y)^2` converges to `teamHistoryPseudoVar`. -/
theorem tendsto_sum_historyCesaroAvg_teamHistoryPseudoVar {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    Tendsto (fun T : ℕ ↦ ∑ i : ι,
      historyCesaroAvg (P i) (ν₀ i) (fun s a ↦ (r i s a - y) ^ 2) (u i) T) atTop
      (𝓝 (teamHistoryPseudoVar P r ν₀ u y)) :=
  tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_historyCesaroAvg_pseudoVar (hP i) (hν₀ i) (hu i) y

/-- The sum of player Cesàro averages of `(r_i - teamHistoryMean)^2` converges to
`teamHistoryVar`. -/
theorem tendsto_sum_historyCesaroAvg_teamHistoryVar {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    Tendsto (fun T : ℕ ↦ ∑ i : ι,
      historyCesaroAvg (P i) (ν₀ i)
        (fun s a ↦ (r i s a - teamHistoryMean P r ν₀ u) ^ 2) (u i) T) atTop
      (𝓝 (teamHistoryVar P r ν₀ u)) :=
  tendsto_sum_historyCesaroAvg_teamHistoryPseudoVar hP hν₀ hu (teamHistoryMean P r ν₀ u)

/-- Within- and between-player ANOVA decomposition of `teamHistoryVar` for convergent history
policies. -/
theorem teamHistoryVar_eq_sum_var_add_between {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    teamHistoryVar P r ν₀ u =
      ∑ i : ι, playerHistoryVar (P i) (r i) (ν₀ i) (u i) +
        ∑ i : ι, (playerHistoryMean (P i) (r i) (ν₀ i) (u i) - teamHistoryMean P r ν₀ u) ^ 2 := by
  rw [teamHistoryVar_def, teamHistoryPseudoVar_apply]
  simp_rw [playerHistoryPseudoVar_eq_playerHistoryVar_add (hP _) (hν₀ _) (hu _),
    Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact quadratic shift relation `teamHistoryPseudoVar P r ν₀ u y = teamHistoryVar P r ν₀ u +
|ι| * (y - teamHistoryMean P r ν₀ u)^2` for convergent history policies. -/
theorem teamHistoryPseudoVar_eq_teamHistoryVar_add [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    teamHistoryPseudoVar P r ν₀ u y =
      teamHistoryVar P r ν₀ u + (Fintype.card ι : ℝ) * (y - teamHistoryMean P r ν₀ u) ^ 2 := by
  rw [teamHistoryPseudoVar_apply, teamHistoryVar_eq_sum_var_add_between hP hν₀ hu]
  simp_rw [playerHistoryPseudoVar_eq_playerHistoryVar_add (hP _) (hν₀ _) (hu _),
    Finset.sum_add_distrib]
  have hsq := sum_sq_sub_eq_card_mul_sq_add
    (fun i ↦ playerHistoryMean (P i) (r i) (ν₀ i) (u i)) y
  dsimp only at hsq; rw [hsq, ← teamHistoryMean_def]; ring

/-- Difference relation `teamHistoryVar = teamHistoryPseudoVar y - |ι| * (y - teamHistoryMean)^2`
for convergent history policies. -/
theorem teamHistoryVar_eq_teamHistoryPseudoVar_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    teamHistoryVar P r ν₀ u =
      teamHistoryPseudoVar P r ν₀ u y -
        (Fintype.card ι : ℝ) * (y - teamHistoryMean P r ν₀ u) ^ 2 := by
  linarith [teamHistoryPseudoVar_eq_teamHistoryVar_add hP hν₀ hu y]

/-- Decoupled sum form `teamHistoryVar = ∑ i, (playerHistoryPseudoVar_i y - (y - μ^u)^2)` for
convergent history policies. -/
theorem teamHistoryVar_eq_sum_pseudoVar_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    teamHistoryVar P r ν₀ u =
      ∑ i : ι, (playerHistoryPseudoVar (P i) (r i) (ν₀ i) (u i) y -
        (y - teamHistoryMean P r ν₀ u) ^ 2) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← teamHistoryPseudoVar_apply, teamHistoryVar_eq_teamHistoryPseudoVar_sub hP hν₀ hu y]

/-- For every convergent history policy `u` and scalar `y`,
`teamHistoryVar P r ν₀ u ≤ teamHistoryPseudoVar P r ν₀ u y`. -/
theorem teamHistoryVar_le_teamHistoryPseudoVar [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    teamHistoryVar P r ν₀ u ≤ teamHistoryPseudoVar P r ν₀ u y := by
  rw [teamHistoryPseudoVar_eq_teamHistoryVar_add hP hν₀ hu y]
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * (y - teamHistoryMean P r ν₀ u) ^ 2 := by positivity
  linarith

/-- `teamHistoryVar P r ν₀ u` is the least element of the range of
`teamHistoryPseudoVar P r ν₀ u`. -/
theorem isLeast_range_teamHistoryPseudoVar [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {r : ∀ i, S i → A i → ℝ} {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    IsLeast (Set.range (teamHistoryPseudoVar P r ν₀ u)) (teamHistoryVar P r ν₀ u) :=
  ⟨⟨teamHistoryMean P r ν₀ u, teamHistoryPseudoVar_teamHistoryMean P r ν₀ u⟩,
    fun _ ⟨y, hy⟩ ↦ hy ▸ teamHistoryVar_le_teamHistoryPseudoVar hP hν₀ hu y⟩

end MultiPlayerHistory

end HistoryTeamVariance

/-! ### 3. Stationary Policy Team Variance and Exact Bridges -/

section StationaryTeamVariance

section SinglePlayerStationary

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Stationary long-run average reward `policyAverageCost r hPπ` of a single unichain policy. -/
noncomputable def playerMean {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  policyAverageCost r hPπ

lemma playerMean_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerMean r hPπ = policyAverageCost r hPπ := rfl

/-- Stationary long-run pseudo variance of a single unichain policy at scalar pseudo mean `y`. -/
noncomputable def playerPseudoVar {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  policyAverageCost (fun s a ↦ (r s a - y) ^ 2) hPπ

lemma playerPseudoVar_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerPseudoVar r hPπ = fun y ↦ policyAverageCost (fun s a ↦ (r s a - y) ^ 2) hPπ := rfl

lemma playerPseudoVar_apply {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    playerPseudoVar r hPπ y = policyAverageCost (fun s a ↦ (r s a - y) ^ 2) hPπ := rfl

/-- Stationary long-run reward variance of a single unichain policy. -/
noncomputable def playerVar {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  playerPseudoVar r hPπ (playerMean r hPπ)

lemma playerVar_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerVar r hPπ = playerPseudoVar r hPπ (playerMean r hPπ) := rfl

@[simp, grind =]
lemma playerPseudoVar_playerMean {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerPseudoVar r hPπ (playerMean r hPπ) = playerVar r hPπ := rfl

/-- Every unichain stationary randomized policy embeds as a convergent history-dependent policy. -/
theorem isConvergentHistoryPolicy_ofStationary {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsConvergentHistoryPolicy P r ν₀ (HistoryPolicy.ofStationary π) :=
  ⟨isHistoryPolicy_ofStationary hπ,
    ⟨policyAverageCost r hPπ, tendsto_historyCesaroAvg_ofStationary r hν₀ hPπ⟩,
    ⟨policyAverageCost (fun s a ↦ (r s a) ^ 2) hPπ,
      tendsto_historyCesaroAvg_ofStationary (fun s a ↦ (r s a) ^ 2) hν₀ hPπ⟩⟩

/-- Bridge identifying `playerHistoryMean` of an embedded unichain stationary policy with
`playerMean`. -/
theorem playerHistoryMean_ofStationary {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerHistoryMean P r ν₀ (HistoryPolicy.ofStationary π) = playerMean r hPπ :=
  (tendsto_historyCesaroAvg_ofStationary r hν₀ hPπ).limUnder_eq

/-- Bridge identifying `playerHistoryPseudoVar` of an embedded unichain stationary policy with
`playerPseudoVar`. -/
theorem playerHistoryPseudoVar_ofStationary {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    playerHistoryPseudoVar P r ν₀ (HistoryPolicy.ofStationary π) y = playerPseudoVar r hPπ y :=
  (tendsto_historyCesaroAvg_ofStationary (fun s a ↦ (r s a - y) ^ 2) hν₀ hPπ).limUnder_eq

/-- Bridge identifying `playerHistoryVar` of an embedded unichain stationary policy with
`playerVar`. -/
theorem playerHistoryVar_ofStationary {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    playerHistoryVar P r ν₀ (HistoryPolicy.ofStationary π) = playerVar r hPπ := by
  rw [playerHistoryVar_def, playerHistoryMean_ofStationary r hν₀ hPπ,
    playerHistoryPseudoVar_ofStationary r hν₀ hPπ, playerVar_def]

/-- Every unichain deterministic stationary policy embeds as a convergent history-dependent
policy. -/
theorem isConvergentHistoryPolicy_ofDeterministic {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsConvergentHistoryPolicy P r ν₀ (HistoryPolicy.ofDeterministic d) := by
  rw [HistoryPolicy.ofDeterministic_def]
  exact isConvergentHistoryPolicy_ofStationary r hν₀
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd

/-- Bridge identifying `playerHistoryMean` of an embedded unichain deterministic policy with
`playerMean`. -/
theorem playerHistoryMean_ofDeterministic {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    playerHistoryMean P r ν₀ (HistoryPolicy.ofDeterministic d) = playerMean r hPd := by
  rw [HistoryPolicy.ofDeterministic_def]
  exact playerHistoryMean_ofStationary r hν₀ hPd

/-- Bridge identifying `playerHistoryPseudoVar` of an embedded unichain deterministic policy with
`playerPseudoVar`. -/
theorem playerHistoryPseudoVar_ofDeterministic {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (y : ℝ) :
    playerHistoryPseudoVar P r ν₀ (HistoryPolicy.ofDeterministic d) y =
      playerPseudoVar r hPd y := by
  rw [HistoryPolicy.ofDeterministic_def]
  exact playerHistoryPseudoVar_ofStationary r hν₀ hPd y

/-- Bridge identifying `playerHistoryVar` of an embedded unichain deterministic policy with
`playerVar`. -/
theorem playerHistoryVar_ofDeterministic {P : S → A → S → ℝ} (r : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    playerHistoryVar P r ν₀ (HistoryPolicy.ofDeterministic d) = playerVar r hPd := by
  rw [HistoryPolicy.ofDeterministic_def]
  exact playerHistoryVar_ofStationary r hν₀ hPd

/-- Quadratic shift identity `playerPseudoVar r hPπ y = playerVar r hPπ + (y - playerMean)^2`. -/
theorem playerPseudoVar_eq_playerVar_add {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    playerPseudoVar r hPπ y = playerVar r hPπ + (y - playerMean r hPπ) ^ 2 := by
  have hexp (z : ℝ) : playerPseudoVar r hPπ z =
      policyAverageCost (fun s a ↦ (r s a) ^ 2) hPπ - 2 * z * playerMean r hPπ + z ^ 2 := by
    rw [playerPseudoVar_apply, playerMean_def]
    simp_rw [policyAverageCost_def, mdpPolicyCost_apply]
    have hrow (s : S) : ∑ a : A, (r s a - z) ^ 2 * π s a =
        (∑ a : A, (r s a) ^ 2 * π s a) - 2 * z * (∑ a : A, r s a * π s a) + z ^ 2 := by
      have hterm (a : A) : (r s a - z) ^ 2 * π s a =
          (r s a) ^ 2 * π s a - 2 * z * (r s a * π s a) + z ^ 2 * π s a := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hπ.row_sum s, mul_one]
    simp_rw [hrow, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, (isProbDist_policyStationary hPπ).sum_eq_one, one_mul]
    congr 1; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp y, playerVar_def, hexp (playerMean r hPπ)]; ring

end SinglePlayerStationary

section MultiPlayerStationary

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Team stationary long-run mean reward `|ι|⁻¹ * ∑ i, playerMean (r i) (hPπ i)`. -/
noncomputable def teamMean {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, playerMean (r i) (hPπ i)

lemma teamMean_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamMean r hPπ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, playerMean (r i) (hPπ i) := rfl

/-- Team stationary long-run pseudo variance `∑ i, playerPseudoVar (r i) (hPπ i) y`. -/
noncomputable def teamPseudoVar {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) : ℝ :=
  ∑ i : ι, playerPseudoVar (r i) (hPπ i) y

lemma teamPseudoVar_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamPseudoVar r hPπ = fun y ↦ ∑ i : ι, playerPseudoVar (r i) (hPπ i) y := rfl

lemma teamPseudoVar_apply {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamPseudoVar r hPπ y = ∑ i : ι, playerPseudoVar (r i) (hPπ i) y := rfl

/-- Team stationary long-run variance evaluated at `teamMean r hPπ`. -/
noncomputable def teamVar {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) : ℝ :=
  teamPseudoVar r hPπ (teamMean r hPπ)

lemma teamVar_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamVar r hPπ = teamPseudoVar r hPπ (teamMean r hPπ) := rfl

@[simp, grind =]
lemma teamPseudoVar_teamMean {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamPseudoVar r hPπ (teamMean r hPπ) = teamVar r hPπ := rfl

/-- Bridge identifying `teamHistoryMean` of embedded unichain stationary policies with `teamMean`.
-/
theorem teamHistoryMean_ofStationary {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamHistoryMean P r ν₀ (fun i ↦ HistoryPolicy.ofStationary (π i)) = teamMean r hPπ := by
  rw [teamHistoryMean_def, teamMean_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ playerHistoryMean_ofStationary (r i) (hν₀ i) (hPπ i)

/-- Bridge identifying `teamHistoryPseudoVar` of embedded unichain stationary policies with
`teamPseudoVar`. -/
theorem teamHistoryPseudoVar_ofStationary {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamHistoryPseudoVar P r ν₀ (fun i ↦ HistoryPolicy.ofStationary (π i)) y =
      teamPseudoVar r hPπ y := by
  rw [teamHistoryPseudoVar_apply, teamPseudoVar_apply]
  exact Finset.sum_congr rfl fun i _ ↦ playerHistoryPseudoVar_ofStationary (r i) (hν₀ i) (hPπ i) y

/-- Bridge identifying `teamHistoryVar` of embedded unichain stationary policies with `teamVar`. -/
theorem teamHistoryVar_ofStationary {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofStationary (π i)) = teamVar r hPπ := by
  rw [teamHistoryVar_def, teamHistoryMean_ofStationary r hν₀ hPπ,
    teamHistoryPseudoVar_ofStationary r hν₀ hPπ, teamVar_def]

/-- Bridge identifying `teamHistoryMean` of embedded unichain deterministic policies with
`teamMean`. -/
theorem teamHistoryMean_ofDeterministic {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain) :
    teamHistoryMean P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) = teamMean r hPd := by
  simp_rw [HistoryPolicy.ofDeterministic_def]
  exact teamHistoryMean_ofStationary r hν₀ hPd

/-- Bridge identifying `teamHistoryPseudoVar` of embedded unichain deterministic policies with
`teamPseudoVar`. -/
theorem teamHistoryPseudoVar_ofDeterministic {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i))
    {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (y : ℝ) :
    teamHistoryPseudoVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) y =
      teamPseudoVar r hPd y := by
  simp_rw [HistoryPolicy.ofDeterministic_def]
  exact teamHistoryPseudoVar_ofStationary r hν₀ hPd y

/-- Bridge identifying `teamHistoryVar` of embedded unichain deterministic policies with `teamVar`.
-/
theorem teamHistoryVar_ofDeterministic {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain) :
    teamHistoryVar P r ν₀ (fun i ↦ HistoryPolicy.ofDeterministic (d i)) = teamVar r hPd := by
  simp_rw [HistoryPolicy.ofDeterministic_def]
  exact teamHistoryVar_ofStationary r hν₀ hPd

/-- Within- and between-player ANOVA decomposition of `teamVar` for unichain stationary policies.
-/
theorem teamVar_eq_sum_var_add_between {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    teamVar r hPπ =
      ∑ i : ι, playerVar (r i) (hPπ i) +
        ∑ i : ι, (playerMean (r i) (hPπ i) - teamMean r hPπ) ^ 2 := by
  rw [teamVar_def, teamPseudoVar_apply]
  simp_rw [playerPseudoVar_eq_playerVar_add (r _) (hπ _) (hPπ _), Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic shift identity `teamPseudoVar r hPπ y = teamVar r hPπ + |ι| * (y - teamMean)^2` for
unichain stationary policies. -/
theorem teamPseudoVar_eq_teamVar_add [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamPseudoVar r hPπ y = teamVar r hPπ + (Fintype.card ι : ℝ) * (y - teamMean r hPπ) ^ 2 := by
  rw [teamPseudoVar_apply, teamVar_eq_sum_var_add_between r hπ hPπ]
  simp_rw [playerPseudoVar_eq_playerVar_add (r _) (hπ _) (hPπ _), Finset.sum_add_distrib]
  have hsq := sum_sq_sub_eq_card_mul_sq_add (fun i ↦ playerMean (r i) (hPπ i)) y
  dsimp only at hsq; rw [hsq, ← teamMean_def]; ring

/-- Difference relation `teamVar r hPπ = teamPseudoVar r hPπ y - |ι| * (y - teamMean r hPπ)^2`
for unichain stationary policies. -/
theorem teamVar_eq_teamPseudoVar_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamVar r hPπ = teamPseudoVar r hPπ y - (Fintype.card ι : ℝ) * (y - teamMean r hPπ) ^ 2 := by
  linarith [teamPseudoVar_eq_teamVar_add r hπ hPπ y]

/-- Decoupled sum form `teamVar = ∑ i, (playerPseudoVar_i y - (y - teamMean)^2)` for unichain
stationary policies. -/
theorem teamVar_eq_sum_pseudoVar_sub [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamVar r hPπ =
      ∑ i : ι, (playerPseudoVar (r i) (hPπ i) y - (y - teamMean r hPπ) ^ 2) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← teamPseudoVar_apply, teamVar_eq_teamPseudoVar_sub r hπ hPπ y]

/-- For every unichain stationary policy profile and scalar `y`,
`teamVar r hPπ ≤ teamPseudoVar r hPπ y`. -/
theorem teamVar_le_teamPseudoVar [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (y : ℝ) :
    teamVar r hPπ ≤ teamPseudoVar r hPπ y := by
  rw [teamPseudoVar_eq_teamVar_add r hπ hPπ y]
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * (y - teamMean r hPπ) ^ 2 := by positivity
  linarith

/-- `teamVar r hPπ` is the least element of the range of `teamPseudoVar r hPπ`. -/
theorem isLeast_range_teamPseudoVar [Nonempty ι] {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hπ : ∀ i, IsStochasticMatrix (π i))
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) :
    IsLeast (Set.range (teamPseudoVar r hPπ)) (teamVar r hPπ) :=
  ⟨⟨teamMean r hPπ, teamPseudoVar_teamMean r hPπ⟩,
    fun _ ⟨y, hy⟩ ↦ hy ▸ teamVar_le_teamPseudoVar r hπ hPπ y⟩

/-- Pseudo-variance performance potential (relative value / bias vector) $\bm{g}_i^{\pi_i}(y)$ of a
single unichain stationary policy at scalar pseudo mean `y`. -/
noncomputable def playerPseudoPotential {S₀ A₀ : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A₀]
    {P₀ : S₀ → A₀ → S₀ → ℝ} (r₀ : S₀ → A₀ → ℝ) {π₀ : Matrix S₀ A₀ ℝ}
    (hPπ₀ : (mdpPolicyTransitionMatrix P₀ π₀).IsUnichain) (y : ℝ) : S₀ → ℝ :=
  policyBias (fun s a ↦ (r₀ s a - y) ^ 2) hPπ₀

lemma playerPseudoPotential_def {S₀ A₀ : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A₀]
    {P₀ : S₀ → A₀ → S₀ → ℝ} (r₀ : S₀ → A₀ → ℝ) {π₀ : Matrix S₀ A₀ ℝ}
    (hPπ₀ : (mdpPolicyTransitionMatrix P₀ π₀).IsUnichain) (y : ℝ) :
    playerPseudoPotential r₀ hPπ₀ y = policyBias (fun s a ↦ (r₀ s a - y) ^ 2) hPπ₀ := rfl

@[simp, grind =]
lemma playerPseudoPotential_apply {S₀ A₀ : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A₀]
    {P₀ : S₀ → A₀ → S₀ → ℝ} (r₀ : S₀ → A₀ → ℝ) {π₀ : Matrix S₀ A₀ ℝ}
    (hPπ₀ : (mdpPolicyTransitionMatrix P₀ π₀).IsUnichain) (y : ℝ) (s : S₀) :
    playerPseudoPotential r₀ hPπ₀ y s = policyBias (fun s' a ↦ (r₀ s' a - y) ^ 2) hPπ₀ s := rfl

/-- Player `i`'s team-variance performance potential $\bm{g}_i^{u_i}$ evaluated at the current team
mean $y = \mu^u$. -/
noncomputable def teamPlayerPotential {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) : S i → ℝ :=
  playerPseudoPotential (r i) (hPπ i) (teamMean r hPπ)

lemma teamPlayerPotential_def {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) :
    teamPlayerPotential r hPπ i = playerPseudoPotential (r i) (hPπ i) (teamMean r hPπ) := rfl

@[simp, grind =]
lemma teamPlayerPotential_apply {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain) (i : ι) (s : S i) :
    teamPlayerPotential r hPπ i s = playerPseudoPotential (r i) (hPπ i) (teamMean r hPπ) s := rfl

end MultiPlayerStationary

end StationaryTeamVariance

end Papers.arxiv_2507_22335
